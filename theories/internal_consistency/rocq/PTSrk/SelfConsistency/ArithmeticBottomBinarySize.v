(** The literal Bottom claim forces ten pair nodes before any field or
    premise tree is examined. Every accepted encoding therefore has length
    at least 76. This is an EA deduction from the actual Binary/Tree facts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticNumeralDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornCases ArithmeticClauseArguments
 ArithmeticBinaryLengthSyntax ArithmeticBinaryLength ArithmeticBottomContexts.
Module ArithmeticBottomBinarySize.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBottomContexts.ArithmeticBottomContexts.

Inductive skeleton:=Leaf|Node (left right:skeleton).
Fixpoint minimum s:=match s with Leaf=>6|Node a b=>S (minimum a+minimum b) end.
(** Labels give the actual field at each leaf of the finite pattern. *)
Inductive pattern : Type:=field (t:term)|pair (a b:pattern).
Fixpoint shape P:=match P with field _=>Leaf|pair a b=>Node (shape a) (shape b) end.
Fixpoint value P:=match P with field t=>t|pair a b=>pair_term (value a) (value b) end.
Fixpoint renamed f P:=match P with field t=>field (rename_term f t)|pair a b=>pair (renamed f a) (renamed f b) end.
Lemma rename_value f P : value (renamed f P)=rename_term f (value P).
Proof. induction P;cbn [value renamed];[reflexivity|rewrite IHP1,IHP2,pair_rename;reflexivity]. Qed.
Lemma rename_shape f P : shape (renamed f P)=shape P.
Proof. induction P;cbn [shape renamed];congruence. Qed.
Definition certified s := forall P,shape P=s -> forall G B R p l,
 derives G (model B R (Succ B)) -> derives G (fact R (Succ B) Binary [value P;p;l]) ->
 derives G (Le (numeral (minimum s)) l).

Local Definition atom_reject G tag B R a b p l :
 branch (binary_atom tag) G B R (Succ B) (invoke Binary [pair_term a b;p;l]) Bot.
Proof.
 unfold branch;rewrite ArithmeticBinaryLength.atom_size,raise_zero.
 match goal with |-derives ?C _=>
 pose proof (argument C (binary_atom tag) R (Succ B) Binary [atom tag;Add (numeral 64) (Mul (numeral 2) (atom tag));numeral 6]
   [pair_term a b;p;l] 0 eq_refl (here _ _)) as E end.
 rewrite ArithmeticBinaryLength.atom_size in E;cbn [nth] in E;unfold up in E;rewrite term_identity in E.
 eapply (pair_small _ a b (tag_number tag));[destruct tag;cbv;lia|apply symmetry;exact E].
Defined.

Local Definition atom_branches G tags B R a b p l P :
 branches (map binary_atom tags) G B R (Succ B) (invoke Binary [pair_term a b;p;l]) P.
Proof.
 induction tags as [|tag tags IH];[exact tt|split;[|exact IH]].
 unfold branch;apply false_elim;exact (atom_reject G tag B R a b p l).
Defined.

Local Definition pair_branch a b (A:certified (shape a)) (B':certified (shape b)) G V R p l
 (HM:derives G (model V R (Succ V))) :
 branch binary_pair G V R (Succ V) (invoke Binary [pair_term (value a) (value b);p;l])
  (Le (numeral (S (minimum (shape a)+minimum (shape b)))) l).
Proof.
 pose proof (push 7 V G _ HM) as M;unfold raise in M;rewrite model_rename in M.
 unfold branch,raise;cbn [rename_formula];rewrite numeral_rename;change (derives (matrix binary_pair R (Succ V) (invoke Binary [pair_term (value a) (value b);p;l])::context 7 V G)
  (Le (numeral (S (minimum (shape a)+minimum (shape b)))) (up 7 l))).
 match goal with |-derives ?C _=>
 pose proof (argument C binary_pair R (Succ V) Binary [pair_term (Var 0) (Var 1);Var 2;Succ (Add (Var 4) (Var 6))]
  [pair_term (value a) (value b);p;l] 0 eq_refl (here _ _)) as ET;
 pose proof (argument C binary_pair R (Succ V) Binary [pair_term (Var 0) (Var 1);Var 2;Succ (Add (Var 4) (Var 6))]
  [pair_term (value a) (value b);p;l] 2 eq_refl (here _ _)) as EL;
 pose proof (premise C binary_pair R (Succ V) (invoke Binary [pair_term (value a) (value b);p;l]) 0 Binary
  [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as FA;
 pose proof (premise C binary_pair R (Succ V) (invoke Binary [pair_term (value a) (value b);p;l]) 1 Binary
  [Var 1;Var 5;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as FB end.
 cbn [nth] in ET;unfold up in ET;rewrite pair_rename in ET.
 eapply right_equality;[exact EL|]. apply ArithmeticSuccessorDeductions.successor_monotone.
 eapply left_equality;[apply ArithmeticNumeralDeductions.add|]. apply ArithmeticAdditionOrder.monotone.
 - apply (A (renamed (fun i=>7+i) a) (rename_shape _ _) _ (up 7 V) (up 7 R) (Var 3) (Var 4));[apply under;exact M|].
   rewrite rename_value. eapply ArithmeticFactTransport.transport;[|exact FA].
   split;[eapply ArithmeticPairDeductions.first;exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
 - apply (B' (renamed (fun i=>7+i) b) (rename_shape _ _) _ (up 7 V) (up 7 R) (Var 5) (Var 6));[apply under;exact M|].
   rewrite rename_value. eapply ArithmeticFactTransport.transport;[|exact FB].
   split;[eapply ArithmeticPairDeductions.second;exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
Theorem all_patterns s : certified s.
Proof.
 induction s as [|a IH b IJ];intros [t|P Q] E G B R p l M F;try discriminate.
 - exact (and_left _ _ _ (ArithmeticBinaryLength.binary_lower G B R t p l M F)).
 - injection E as <- <-.
   eapply checker;[|exact M|eapply and_left;exact F|eapply and_right;exact F].
   split;[exact (pair_branch P Q IH IJ G B R p l M)|apply atom_branches].
Qed.
Definition bottom_pattern t r cs :=
 let leaf:=field in let constructor:=fun tag a=>pair (leaf (atom tag)) a in
 let type:=constructor TPi (pair (constructor TSort (leaf (nc 0))) (constructor TVar (leaf (nc 0)))) in
 let judgment:=constructor CVar (pair (leaf (nc 0)) (pair (leaf (atom GEmpty)) (pair (leaf t) type))) in
 pair judgment (pair (leaf r) (leaf cs)).
Theorem bottom_size G B R t r cs p l (M:derives G (model B R (Succ B)))
 (F:derives G (fact R (Succ B) Binary [pair_term (tj (nc 0) (atom GEmpty) t bottom) (pair_term r cs);p;l])) :
 derives G (Le (numeral 76) l).
Proof. exact (all_patterns _ (bottom_pattern t r cs) eq_refl G B R p l M F). Qed.
End ArithmeticBottomBinarySize.
Print Assumptions ArithmeticBottomBinarySize.all_patterns.
Print Assumptions ArithmeticBottomBinarySize.bottom_size.
