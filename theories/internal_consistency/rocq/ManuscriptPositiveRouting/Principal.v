(** Read both marked subproofs from the physical principal application.
    Conversion will be handled by a recursive call on its smaller child. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveRouting Require Import Settings Recursion.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassLabels Require Import CertificateLabels LabelViews.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticSourceModelWitnesses ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma cert_ren a f:rn f(app_cert a)=app_cert(act f a).
Proof. unfold app_cert;rewrite LabelViews.code_ren;reflexivity. Qed.
Lemma product_ren a f:rn f(product a)=product(act f a).
Proof. unfold product,prod,ap,sort;rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma marks G LV LH a h Z(M:derives G(CertificateLabels.model LV LH))(P:derives G(CertificateLabels.row LV LH(app_cert a)h))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall l u,
 derives J(CertificateLabels.row(rn f LV)(rn f LH)(rn f(a 9))l)->derives J(CertificateLabels.row(rn f LV)(rn f LH)(rn f(a 10))u)->
 derives J(Eq(ap l u)(rn f h))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(LabelViews.inspect _ _ _ _ _ _ M P);intros k J f v m C H children.
 destruct k;rewrite cert_ren in C;unfold app_cert in C;
 try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact C];discriminate].
 pose(parts:=ArithmeticTreeDeductions.unary_injective _ CApplication _ _ C).
 apply(use _ _ m (v 8)(v 9));[| |exact H].
 - eapply two_equal;[exact(LabelViews.component _ _ _ 6 parts eq_refl)|apply eq_reflexivity|exact(children 0 _ _ eq_refl)].
 - eapply two_equal;[exact(LabelViews.component _ _ _ 7 parts eq_refl)|apply eq_reflexivity|exact(children 1 _ _ eq_refl)].
Qed.
Lemma orig_ren G J f e a (m:ArithmeticSourceModelWitnesses.extends G J f)
 (P:TypingViews.premises G(e 11)(Succ(e 10))(TypingProgram.original elim_app a)):
 TypingViews.premises J(rn f(e 11))(Succ(rn f(e 10)))(TypingProgram.original elim_app(act f a)).
Proof.
 intros [|[|[|[|i]]]] op ys E;cbn [TypingProgram.original nth_error]in E;try(destruct i;discriminate);inversion E;subst.
 all:first[let r:=fresh in pose proof(m _ (P 0 _ _ eq_refl))as r;rewrite fact_rename in r;exact r|
 let r:=fresh in pose proof(m _ (P 1 _ _ eq_refl))as r;rewrite fact_rename in r;exact r|
 let r:=fresh in pose proof(m _ (P 2 _ _ eq_refl))as r;rewrite fact_rename in r;exact r|
 let r:=fresh in pose proof(m _ (P 3 _ _ eq_refl))as r;rewrite fact_rename in r;exact r].
Qed.
