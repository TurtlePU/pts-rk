(** Give the outer induction the same proof key in the typing and label
    rows, bounded by the old application's own allowance. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticFormulaActions ArithmeticSourceModelWitnesses.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require TypingViews GradeInduction.
From ManuscriptPassCertificateCost Require Composition Double.
From ManuscriptOperandWeakening Require Result.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation sh := shift_term.
Definition judgment X S Y M n D E s h T g base old :=
 BEx (Double.ceiling (Composition.weight base old))
   (CertificateLabels.paired (sh Y)(sh M)(sh X)(sh S)(sh n)(sh D)(sh E)(Var 0)(sh s)(sh h)(sh T)(sh g)).
Lemma judgment_ren X S Y M n D E s h T g base old f :
 rename_formula f (judgment X S Y M n D E s h T g base old) =
 judgment (rn f X)(rn f S)(rn f Y)(rn f M)(rn f n)(rn f D)(rn f E)
   (rn f s)(rn f h)(rn f T)(rn f g)(rn f base)(rn f old).
Proof. unfold judgment,BEx; cbn [rename_formula]; rewrite Result.pair_ren, !ArithmeticFormulaActions.rename_shift;
 reflexivity. Qed.
Lemma small X S Y M n D E s h T g base old : bounded (judgment X S Y M n D E s h T g base old).
Proof. apply bounded_ex,bounded_and; apply fact_bounded. Qed.
Lemma put G X S Y M n D E s h T g base old q
 (cost:derives G(Composition.ticket base old q))
 (typed:derives G(CertificateLabels.paired Y M X S n D E q s h T g)):
 derives G(judgment X S Y M n D E s h T g base old).
Proof. apply (ex_intro _ _ q); unfold inst, judgment, CertificateLabels.paired,CertificateLabels.row,
   GradeInduction.typed; cbn [subst_formula]; rewrite !fact_subst;
 cbn [map subst_term replace_zero]; rewrite !ArithmeticEquality.instantiate_shift_term; exact (and_intro _ _ _ cost typed). Qed.
Lemma read G X S Y M n D E s h T g base old Z
 (got:derives G(judgment X S Y M n D E s h T g base old))
 (use:forall J f,TypingViews.moves G J f->forall q,derives J(Composition.ticket(rn f base)(rn f old)q)->
   derives J(CertificateLabels.paired(rn f Y)(rn f M)(rn f X)(rn f S)(rn f n)(rn f D)(rn f E)q
     (rn f s)(rn f h)(rn f T)(rn f g))->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim; [exact got|].
 match goal with |-derives (?A :: ?I) _=>exact(use _ Datatypes.S
  (ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)(and_left _ _ _(here I A))(and_right _ _ _(here I A)))end.
Qed.
Print Assumptions read.
