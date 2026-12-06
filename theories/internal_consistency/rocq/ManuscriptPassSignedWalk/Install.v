(** Install the renewed signed witness and child at a physical six-rule
    conversion.  Both receive credit against their original fields. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticTreeCodes ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions ArithmeticCallSyntax ArithmeticFormulaActions ArithmeticTermTowerBounds.
From ManuscriptPassCertificateCost Require Conversion Growth.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassSignedCut Require PaidStep.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation sh:=shift_term. Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation pair:=CertificateLabels.paired.
Definition credit b:=Add (ArithmeticTreeCodes.numeral 32) b.
Definition result LV LH TV TH n D E s h F g bill:=BEx TV
 (And (Storage.paid (sh bill) (Var 0)) (pair (sh LV) (sh LH) (sh TV) (sh TH) (sh n) (sh D)
  (sh E) (Var 0) (sh s) (sh h) (sh F) (sh g))).
Lemma result_ren LV LH TV TH n D E s h F g bill f :
 rename_formula f (result LV LH TV TH n D E s h F g bill)=
 result (rn f LV) (rn f LH) (rn f TV) (rn f TH) (rn f n) (rn f D) (rn f E) (rn f s) (rn f h)
  (rn f F) (rn f g) (rn f bill).
Proof. unfold result,BEx,CertificateLabels.paired,CertificateLabels.row,typed;cbn [rename_formula];
 rewrite Growth.paid_ren,!fact_rename;cbn [map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G LV LH TV TH n D E s h F g bill q
 (p:derives G (And (Storage.paid bill q) (pair LV LH TV TH n D E q s h F g))) :
 derives G (result LV LH TV TH n D E s h F g bill).
Proof. apply (ex_intro _ _ q);unfold inst,CertificateLabels.paired,CertificateLabels.row,typed;
 cbn [subst_formula];rewrite Growth.paid_sub,!fact_subst;cbn [map subst_term replace_zero];
 rewrite !ArithmeticEquality.instantiate_shift_term;apply and_intro;[exact (Workspace.field _ _ _ _ _ 3
  (and_left _ _ _ (and_right _ _ _ p)))|exact p]. Qed.
Lemma pair_ren LV LH TV TH n D E q s h F g f : rename_formula f (pair LV LH TV TH n D E q s h F g)=
 pair (rn f LV) (rn f LH) (rn f TV) (rn f TH) (rn f n) (rn f D) (rn f E) (rn f q) (rn f s) (rn f h) (rn f F) (rn f g).
Proof. unfold CertificateLabels.paired,CertificateLabels.row,typed;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma credit_ren b f:rn f (credit b)=credit (rn f b).
Proof. unfold credit;cbn [rename_term];rewrite ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma cert_ren A B p key f:rn f (Conversion.cert A B p key)=Conversion.cert (rn f A) (rn f B) (rn f p) (rn f key).
Proof. unfold Conversion.cert;rewrite LabelViews.code_ren;reflexivity. Qed.

Theorem write G W R TV TH b LV LH n D E s h g A B p key C F q x y
 (receiver:derives G (TypingProgram.model TV R (Succ W) TH)) (labels:derives G (CertificateLabels.model LV LH))
 (space:derives G (Le (it 256 W) TV)) (mark_space:derives G (Le (it 256 W) LV))
 (width:derives G (Le (credit b) W)) (old:derives G (Le (Conversion.cert A B p key) W))
 (data:Conversion.data G (credit b) [n;D;E;C;F;s;h;g;x;y])
 (cost:derives G (Storage.paid (Add (credit b) p) q))
 (child:derives G (pair LV LH TV TH n D E q s h C g))
 (left:derives G (erases TV TH n C x)) (right:derives G (erases TV TH n F y))
 (eqn:derives G (PaidStep.ticket Tree TV TH b key n x y)):
 derives G (result LV LH TV TH n D E s h F g (Add (credit b) (Conversion.cert A B p key))).
Proof.
 eapply (PaidStep.read _ _ _ _ _ _ _ _ _ _ eqn);intros J f r mv price row.
 rewrite result_ren;cbn [rename_term];rewrite credit_ren,cert_ren.
 pose proof (mv _ receiver) as six;rewrite model_ren in six.
 pose proof (mv _ labels) as marks;unfold CertificateLabels.model in marks;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename in marks.
 pose proof (mv _ left) as lc;pose proof (mv _ right) as rc;rewrite erases_ren in lc,rc.
 pose proof (mv _ child) as sub;rewrite pair_ren in sub.
 pose proof (mv _ space) as room;pose proof (mv _ mark_space) as more;cbn [rename_formula] in room,more;
 rewrite ArithmeticTermTowerBounds.iterate_rename in room,more.
 pose proof (mv _ width) as bw;pose proof (mv _ old) as src;cbn [rename_formula] in bw,src;
 rewrite credit_ren in bw;rewrite cert_ren in src.
 pose proof (mv _ cost) as iq;rewrite Growth.paid_ren in iq;cbn [rename_term] in iq;rewrite credit_ren in iq.
 eapply put. eapply Conversion.write;[exact six|exact marks|exact room|exact more|exact bw|exact src| |exact iq|
 exact price|exact sub|exact lc|exact rc|exact row].
 intros i;pose proof (mv _ (data i)) as v;cbn [rename_formula] in v;rewrite credit_ren in v.
 destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];first [exact v|destruct i;exact v].
Qed.
Print Assumptions write.
