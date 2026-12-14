(** Reuse the largest of the parent's workspace and its two child keys.
    Doubling a workspace immediately below its fee ceiling is unnecessary. *)
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticSourceModelWitnesses.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation sh:=shift_term.
Definition rows a b c top z:=And(Le a z)(And(Le b z)(And(Le c z)(Le(it 256 z)top))).
Definition room a b c top:=BEx top(rows(sh a)(sh b)(sh c)(sh top)(Var 0)).
Lemma put G a b c top z (A:le G a z)(B:le G b z)(C:le G c z)(fee:le G(it 256 z)top):derives G(room a b c top).
Proof.
 apply(ex_intro _ _ z);unfold rows,inst;cbn[subst_formula];rewrite ArithmeticTermTowerBounds.iterate_subst,!ArithmeticEquality.instantiate_shift_term.
 exact(and_intro _ _ _(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G z)fee)
  (and_intro _ _ _ A(and_intro _ _ _ B(and_intro _ _ _ C fee)))).
Qed.
Theorem select G a b c top (A:le G(it 256 a)top)(B:le G(it 256 b)top)(C:le G(it 256 c)top):derives G(room a b c top).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G a b)| |].
 - eapply or_elim;[apply ArithmeticDiscreteOrder.compare with(s:=b)(t:=c)| |].
   + eapply put;[eapply transitive;[apply under,here|apply here]|apply here|apply reflexive|apply under,under,C].
   + eapply put;[apply under,here|apply reflexive|apply ArithmeticCallBounds.forget_successor,here|apply under,under,B].
 - eapply or_elim;[apply ArithmeticDiscreteOrder.compare with(s:=a)(t:=c)| |].
   + eapply put;[apply here|eapply transitive;[apply ArithmeticCallBounds.forget_successor,under,here|apply here]|apply reflexive|apply under,under,C].
   + eapply put;[apply reflexive|apply ArithmeticCallBounds.forget_successor,under,here|apply ArithmeticCallBounds.forget_successor,here|apply under,under,A].
Qed.
Theorem read G a b c top Z (fund:derives G(room a b c top))
 (use:forall J f,mv G J f->forall z,le J(rename_term f a)z->le J(rename_term f b)z->le J(rename_term f c)z->
  le J(it 256 z)(rename_term f top)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact fund|]. match goal with |-derives (?F::?ctx) _=>
 pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(h:=and_right _ _ _(here ctx F)) end.
 apply(use _ S m(Var 0));repeat first[exact h|exact(and_left _ _ _ h)|apply and_right in h].
Qed.
Print Assumptions select.
