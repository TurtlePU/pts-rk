(** Invert a physical CAbstraction under an arbitrary deletion cutoff and
    return its seven head equalities, six stored fields and actual request. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticTreeDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptPassLabels Require LabelViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptDeletionWalk Require Import Rules Invariant Services Abstraction LambdaRule.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
From ManuscriptPricedOneConversion Require Lambda.
From ManuscriptRetainedRoot Require Coordinates.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Definition shape (x:env) ca cb A b B k := Eq(x 0)(Lambda.key ca cb A b B k).
Definition aligned G (a x:env) := forall i,i<7->derives G(Eq(coords intro_lam a i)(x i)).
Definition slots G (a:env) ca cb A b B k := forall i,i<6->
 derives G(Eq(nth i[a 3;a 4;a 5;a 6;a 7;a 8]Zero)(nth i[ca;cb;A;b;B;k]Zero)).
Theorem inspect G p x w ca cb A b B k Z
 (fixed0:derives G(fixed p))(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (typed:derives G(TypingInduction.judgment p x))(service:derives G(Coordinates.service p x w))
 (fits:forall i,i<16->derives G(Le(w i)(p 25)))(shaped:derives G(shape x ca cb A b B k))
 (use:forall J f,moves G J f->forall a,aligned J a(act f x)->
  slots J a(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k)->
  LambdaRule.packet J(act f p)a(act f w)->derives J(Request.test State.formula(act f p)(coords intro_lam a)(act f w))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(TypingViews.inspect _ _ _ _ _ types _ _ _ type_group type_family old typed).
 intros op valid;destruct op;cbn in valid;try solve[exfalso;intuition discriminate].
 all:intros J f a mv head kids raw.
 all:pose proof(mv _ shaped)as key;unfold shape in key;cbn [rename_formula]in key;rewrite Lambda.key_ren in key.
 all:pose(literal:=transitivity _ _ _ _ (head 3)key).
 1-3,5,6:apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact literal];discriminate.
 assert(eqns:aligned J a(act f x)).
 { intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;
   first[exact(head 3)|exact(head 0)|exact(head 1)|exact(head 2)|exact(head 4)|exact(head 5)|exact(head 6)]. }
 pose(fields:=ArithmeticTreeDeductions.unary_injective _ CAbstraction _ _ literal).
 pose proof(mv _ service)as rs;rewrite Coordinates.renamed in rs.
 pose(exact_at:=Coordinates.move J(act f p)(act f x)(coords intro_lam a)(act f w)
  (fun i hi=>symmetry _ _ _ (eqns i hi))rs).
 pose proof(mv _ fixed0)as env0;rewrite fixed_ren in env0.
 pose(banks:=raw_banks _ (act f p)env0).
 pose(cp:=LookupBanks.copy _ _ banks 0 10 ltac:(cbn;auto)ltac:(cbn;tauto)
  (transitive _ _ _ _ (sz _ _ banks)(zw _ _ banks))).
 eapply(use J f mv a eqns).
 - intros i hi;destruct i as [|[|[|[|[|[|i]]]]]];try lia;
   first[exact(LabelViews.component _ _ _ 0 fields eq_refl)|exact(LabelViews.component _ _ _ 1 fields eq_refl)|
    exact(LabelViews.component _ _ _ 2 fields eq_refl)|exact(LabelViews.component _ _ _ 3 fields eq_refl)|
    exact(LabelViews.component _ _ _ 4 fields eq_refl)|exact(LabelViews.component _ _ _ 5 fields eq_refl)].
 - exact(env0,and_left _ _ _ exact_at,and_intro _ _ _ (cp _ _(raw 0 _ _ eq_refl))
   (and_intro _ _ _ (cp _ _(raw 1 _ _ eq_refl))(cp _ _(raw 2 _ _ eq_refl))),kids 0 _ _ eq_refl,fun i hi=>mv _ (fits i hi)).
 - exact(and_right _ _ _ exact_at).
Qed.
Print Assumptions inspect.
