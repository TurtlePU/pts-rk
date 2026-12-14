(** Keep the selected proof key in the paired row while moving it into
    the final shared checker. The bound is independent of every width. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticSourceModelWitnesses ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticFactTransport.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptOperandWeakening Require Result.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation sh := shift_term.
Local Abbreviation paired := CertificateLabels.paired.
Definition at_key (p:env)n D E s m T g fee:=BEx fee
 (paired(sh(p 16))(sh(p 17))(sh(p 14))(sh(p 15))(sh n)(sh D)(sh E)(Var 0)(sh s)(sh m)(sh T)(sh g)).
Lemma ren p n D E s m T g fee f:rename_formula f(at_key p n D E s m T g fee)=
 at_key(act f p)(rn f n)(rn f D)(rn f E)(rn f s)(rn f m)(rn f T)(rn f g)(rn f fee).
Proof. unfold at_key,BEx;cbn [rename_formula];rewrite Result.pair_ren;cbn [rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G (p:env)n D E s m T g fee q (bound:derives G(Le q fee))
 (pair:derives G(paired(p 16)(p 17)(p 14)(p 15)n D E q s m T g)):derives G(at_key p n D E s m T g fee).
Proof. apply(ex_intro _ _ q);unfold inst,paired,CertificateLabels.row,GradeInduction.typed;cbn [subst_formula];rewrite !fact_subst;
 cbn [map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ bound pair). Qed.
Lemma read G p n D E s m T g fee Z (chosen:derives G(at_key p n D E s m T g fee))
 (use:forall J f,TypingViews.moves G J f->forall q,derives J(Le q(rn f fee))->
 derives J(paired(rn f(p 16))(rn f(p 17))(rn f(p 14))(rn f(p 15))(rn f n)(rn f D)(rn f E)q(rn f s)(rn f m)(rn f T)(rn f g))->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact chosen|].
 match goal with |-derives (?A::?J) _=>exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)
 (and_left _ _ _(here J A))(and_right _ _ _(here J A)))end. Qed.
Lemma grade G p n D E s m T g g' fee (eq:derives G(Eq g g'))(chosen:derives G(at_key p n D E s m T g fee)):
 derives G(at_key p n D E s m T g' fee).
Proof.
 eapply(read _ _ _ _ _ _ _ _ _ _ _ chosen);intros J f mv q bound pair;rewrite ren.
 apply(put _ _ _ _ _ _ _ _ _ _ q bound);apply and_intro;[|exact(and_right _ _ _ pair)].
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pair)];repeat split;first[exact(mv _ eq)|apply eq_reflexivity|exact tt].
Qed.
