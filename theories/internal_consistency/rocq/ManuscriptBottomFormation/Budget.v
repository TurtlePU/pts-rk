(** The fixed original formation and all of its installation rows fit in
    the first setup block, independently of the incoming proof. *)
From Stdlib Require Import List Lia.
From ManuscriptBottomFormation Require Import Original Classifier.
From ManuscriptProbeEntry Require ProbeBounds.
From ManuscriptArithmeticTyping Require TypingProgram HeadFacts.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallTowerHeights ArithmeticCallSyntax
 ArithmeticTypedSourceTreeViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.

(** Computing height after expanding a physical pair visits each of its
    two arguments several times. Keep the pairs intact during evaluation. *)
Inductive shape := digit (n:nat) | packed (x y:shape) | plus (x y:shape).
Local Fixpoint denote t := match t with
 |digit n => numeral n |packed x y => pair_term (denote x) (denote y)
 |plus x y => Add (denote x) (denote y) end.
Local Fixpoint levels t := match t with
 |digit n => n |packed x y => ArithmeticCallTowerHeights.pair_height (levels x) (levels y)
 |plus x y => S (S (Nat.max (levels x) (levels y))) end.
Local Lemma exact_height t : height (denote t)=levels t.
Proof.
 induction t;cbn [denote levels];[apply ArithmeticCallTowerHeights.numeral_height|
 rewrite ArithmeticCallTowerHeights.pair_height_exact|cbn [height]];congruence.
Qed.
Local Lemma closed t f : subst_term f (denote t)=denote t.
Proof.
 induction t;cbn [denote];[apply ArithmeticCallSyntax.numeral_subst|
 rewrite ArithmeticCallSyntax.pair_subst|cbn [subst_term]];congruence.
Qed.
Local Ltac quote_shape t :=
 lazymatch t with
 |numeral ?n => constr:(digit n)
 |Zero => constr:(digit 0)
 |Succ Zero => constr:(digit 1)
 |nc ?n => let code:=eval vm_compute in (StructuralCodes.encode_nat n) in
           let tree:=eval cbv iota beta delta [literal tag_number] in (literal code) in quote_shape tree
 |pair_term ?x ?y => let a:=quote_shape x in let b:=quote_shape y in constr:(packed a b)
 |Add ?x ?y => let a:=quote_shape x in let b:=quote_shape y in constr:(plus a b)
 |?other => fail 0 "Unrecognized formation expression" other
 end.
Local Definition rows_shape : shape.
Proof.
 let t:=eval cbv beta iota zeta delta [lines fee at_rule at_node cons_tree map ObserverRows.sum
   fold_right t0 t1 t2 t3 proof j0 j1 j2 j3 j4 node key cj tj codes unary binary atom
   ArithmeticTypedSourceTreeViews.bottom_type HeadFacts.probe_types HeadFacts.empty
   ProbeRaw.U ProbeRaw.fresh TypingProgram.var TypingProgram.sort TypingProgram.extend
   invoke tuple_term opcode_number tag_number] in (ObserverRows.sum (map fee lines)) in
 let s:=quote_shape t in exact s.
Defined.
Local Lemma rows_cost G b : derives G (Le (denote rows_shape) (iterate 1024 b)).
Proof.
 eapply transitive;[rewrite <- (closed rows_shape (fun _=>Zero));apply expression_bound;intro;apply zero|].
 apply height_monotone;rewrite exact_height;vm_compute;lia.
Qed.
Theorem room G b : derives G (Le Original.width (iterate 1026 b)).
Proof.
 change (derives G (Le (Add ProbeRaw.width (denote rows_shape)) (iterate 2 (iterate 1024 b)))).
 apply sum_bound;[exact(fst (ProbeBounds.room G Zero Zero b (zero _ _) (zero _ _)))|apply rows_cost].
Qed.
Print Assumptions room.
