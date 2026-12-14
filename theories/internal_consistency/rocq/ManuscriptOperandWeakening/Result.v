(** A weakened judgment stores the new physical proof and its label row
    together, with a bound measured against the input proof. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticSourceModelWitnesses ArithmeticFormulaActions.
From ManuscriptPassLabels Require Import CertificateLabels.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sh:=shift_term. Local Abbreviation rn:=rename_term.
Definition proof_at LV LH TV TH n D E c s h T g:=
 BEx(ArithmeticPairSquaring.square c)(paired(sh LV)(sh LH)(sh TV)(sh TH)(sh n)(sh D)(sh E)(Var 0)(sh s)(sh h)(sh T)(sh g)).
Lemma pair_ren LV LH TV TH n D E c s h T g f:
 rename_formula f(paired LV LH TV TH n D E c s h T g)=
 paired(rn f LV)(rn f LH)(rn f TV)(rn f TH)(rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f h)(rn f T)(rn f g).
Proof. unfold paired,CertificateLabels.row,typed;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma proof_ren LV LH TV TH n D E c s h T g f:
 rename_formula f(proof_at LV LH TV TH n D E c s h T g)=
 proof_at(rn f LV)(rn f LH)(rn f TV)(rn f TH)(rn f n)(rn f D)(rn f E)(rn f c)(rn f s)(rn f h)(rn f T)(rn f g).
Proof. unfold proof_at,BEx;cbn[rename_formula];rewrite pair_ren;cbn[rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G LV LH TV TH n D E c s h T g p (price:derives G(Le p(ArithmeticPairSquaring.square c)))
 (P:derives G(paired LV LH TV TH n D E p s h T g)):derives G(proof_at LV LH TV TH n D E c s h T g).
Proof. apply(ex_intro _ _ p);unfold inst,paired,CertificateLabels.row,typed;cbn[subst_formula];rewrite !fact_subst;cbn[map subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption. Qed.
Lemma open_proof G LV LH TV TH n D E c s h T g Z(P:derives G(proof_at LV LH TV TH n D E c s h T g))
 (use:forall J f,TypingViews.moves G J f->forall p,derives J(Le p(ArithmeticPairSquaring.square(rn f c)))->
 derives J(paired(rn f LV)(rn f LH)(rn f TV)(rn f TH)(rn f n)(rn f D)(rn f E)p(rn f s)(rn f h)(rn f T)(rn f g))->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact P|].
 match goal with |-derives (?A::?J) _=>exact(use _ S (ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)
 (and_left _ _ _(here J A))(and_right _ _ _(here J A)))end. Qed.
