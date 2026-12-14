(** Required binder operation for general substitution under erasure.
    The caller's bounded predicate D remembers the provenance of this one
    operand. Its four leading variables are depth, cutoff, full operand
    and erased operand. The remaining variables come from the environment. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureSubstitute Require Import RawWrites.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation sh:=shift_term.

Definition provenance D e n k u w:=RoundLogic.call D [n;k;u;w] e.
Definition live D e n k u w:=
 And(Le w(e 6))(And(scoped(e 22)(e 23)n w)
 (And(erases(e 12)(e 13)n u w)(provenance D e n k u w))).
Definition written D e n k w u' y:=
 And(shifted(e 14)(e 15)w y)(live D e(Succ n)(Succ k)u' y).
Definition next D e n k w u':=BEx(e 6)
 (written D(RoundLogic.mapped sh e)(sh n)(sh k)(sh w)(sh u')(Var 0)).
Lemma live_sub D e n k u w s:subst_formula s(live D e n k u w)=
 live D(RoundLogic.mapped(st s)e)(st s n)(st s k)(st s u)(st s w).
Proof. unfold live,provenance,scoped,original,erases;cbn[subst_formula];rewrite !fact_subst,RoundLogic.call_sub;reflexivity. Qed.
Lemma live_ren D e n k u w f:rename_formula f(live D e n k u w)=
 live D(RoundLogic.mapped(rn f)e)(rn f n)(rn f k)(rn f u)(rn f w).
Proof. unfold live,provenance,scoped,original,erases;cbn[rename_formula];rewrite !fact_rename,RoundLogic.call_ren;reflexivity. Qed.
Lemma written_sub D e n k w u y s:subst_formula s(written D e n k w u y)=
 written D(RoundLogic.mapped(st s)e)(st s n)(st s k)(st s w)(st s u)(st s y).
Proof. unfold written,shifted,original;cbn[subst_formula];rewrite fact_subst,live_sub;reflexivity. Qed.
Lemma live_small D e n k u w (d:bounded D):bounded(live D e n k u w).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|apply RoundLogic.call_bounded,d]]]. Qed.
Lemma next_small D e n k w u (d:bounded D):bounded(next D e n k w u).
Proof. apply bounded_ex,bounded_and;[apply fact_bounded|apply live_small,d]. Qed.

Lemma put G D e n k w u' y (s:derives G(shifted(e 14)(e 15)w y))(l:derives G(live D e(Succ n)(Succ k)u' y)):
 derives G(next D e n k w u').
Proof.
 apply(ex_intro _ _ y);unfold inst;cbn[subst_formula];rewrite written_sub.
 cbn[subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 change(derives G(And(Le y(e 6))(written D
   (fun j=>subst_term(replace_zero y)(sh(e j)))n k w u' y))).
 replace (written D(fun j=>subst_term(replace_zero y)(sh(e j)))n k w u' y)
 with (written D e n k w u' y).
 - exact(and_intro _ _ _(and_left _ _ _ l)(and_intro _ _ _ s l)).
 - unfold written,live,provenance,shifted,scoped,original,erases;rewrite !ArithmeticEquality.instantiate_shift_term.
   f_equal;f_equal;f_equal;f_equal;apply RoundLogic.call_ext;intro j;symmetry;apply ArithmeticEquality.instantiate_shift_term.
Qed.

Definition read G D e n k w u' Z (p:derives G(next D e n k w u'))
 (use:forall J f y,moves G J f->derives J(shifted(rn f(e 14))(rn f(e 15))(rn f w)y)->
   derives J(live D(RoundLogic.mapped(rn f)e)(Succ(rn f n))(Succ(rn f k))(rn f u')y)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact p|]. apply(use _ S(Var 0));[intros A a;apply under,renaming,a|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. Qed.

(** P is the caller's background formula in the same environment. Only this
    callback can ask for another operand. Its output has no Substitute or
    equality row and refers only to the shifted operand. *)
Definition provider D P:=forall G e n k u w t a t' u',
 derives G(subst_formula e P)->derives G(Le k n)->
 derives G(erases(e 1)(e 2)(Succ n)t a)->derives G(sub(e 3)(e 4)k u t t')->
 derives G(live D e n k u w)->derives G(shifted(e 3)(e 4)u u')->derives G(next D e n k w u').
Print Assumptions put.
Print Assumptions read.

Lemma next_ren D e n k w u f:rename_formula f(next D e n k w u)=
 next D(RoundLogic.mapped(rn f)e)(rn f n)(rn f k)(rn f w)(rn f u).
Proof.
 unfold next,BEx,written;cbn[rename_formula];unfold shifted,original;rewrite fact_rename,live_ren.
 unfold live,provenance,RoundLogic.mapped;cbn[map rename_term];rewrite !ArithmeticFormulaActions.rename_shift.
 repeat first [apply RoundLogic.call_ext;intro j;apply ArithmeticFormulaActions.rename_shift|f_equal].
Qed.
