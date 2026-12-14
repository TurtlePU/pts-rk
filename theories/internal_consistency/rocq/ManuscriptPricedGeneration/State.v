(** Inputs at an actual pair of processed children, using precisely the
    register order of Principal.data. Separate the inherited numerical
    height from the widths used for temporary original and six tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Path.
From ManuscriptHitGeneration Require Principal Tables.
From ManuscriptHitCaller Require FamilyPath.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptHitPricedProjection Require Transfer.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedGeneration Require SpinePrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition full(a:env):=prod(a 4)(a 5)(a 6)(a 7).
Record request G (e a:env) h:Type:={
 models:derives G(Path.resources e);
 operator:derives G(Principal.operator e a); operand:derives G(Principal.operand e a);
 dn:derives G(fact(e 3)(Succ(e 2))Natural[a 4;a 8]); cn:derives G(fact(e 3)(Succ(e 2))Natural[a 5;a 9]);
 opfit:le G(a 10)(Q h); argfit:le G(a 11)(Q h); caller:le G(full a)(Q h)
}.
Arguments models {_ _ _ _}. Arguments operator {_ _ _ _}. Arguments operand {_ _ _ _}.
Arguments dn {_ _ _ _}. Arguments cn {_ _ _ _}. Arguments opfit {_ _ _ _}. Arguments argfit {_ _ _ _}. Arguments caller {_ _ _ _}.
Lemma move G J f e a h (m:moves G J f)(s:request G e a h):request J(act f e)(act f a)(rn f h).
Proof. constructor.
 - pose proof(m _ (models s))as w;rewrite Path.resources_ren in w;exact w.
 - pose proof(m _ (operator s))as w;rewrite Principal.operator_ren in w;exact w.
 - pose proof(m _ (operand s))as w;unfold Principal.operand in w;rewrite TypedCap.paired_ren in w;exact w.
 - pose proof(m _ (dn s))as w;rewrite fact_rename in w;exact w.
 - pose proof(m _ (cn s))as w;rewrite fact_rename in w;exact w.
 - exact(m _ (opfit s)).
 - exact(m _ (argfit s)).
 - pose proof(m _ (caller s))as w;cbn [rename_formula]in w;unfold full in w;rewrite Body.prod_ren in w;exact w.
Qed.
Definition old G e a h(s:request G e a h):Models.models G(e 2)(e 3)(e 0)(e 1)(e 4)(e 5):=
 Models.Build_models _ _ _ _ _ _ _ (and_left _ _ _(and_right _ _ _(models s)))
 (and_left _ _ _(and_left _ _ _(models s)))(and_right _ _ _(and_left _ _ _(models s))).
Definition bill h:=Transfer.price h(SpinePrice.height h).
Definition projected n h:=it 410(Transfer.seed n h(SpinePrice.height h)).
Definition raw_width n h:=it 374(Transfer.seed n h(SpinePrice.height h)).
Definition base e h:=Add(Tables.seed e)(projected(e 6)h).
Definition width e h:=Workspace.price(base e h).
Definition stage e:=FamilyPath.width(Add(Tables.seed e)(e 15)).
Lemma covers G e h:Receiver.covers G(e 2)(e 0)(e 4)(base e h).
Proof. destruct(Tables.prices G e)as [[v w]l];pose(b:=ArithmeticAdditionCancellation.extend_right G(Tables.seed e)(projected(e 6)h)).
 constructor;eapply transitive;[exact w|exact b|exact v|exact b|exact l|exact b]. Qed.
Lemma output_raw G e h:le G(raw_width(e 6)h)(base e h).
Proof. eapply transitive with(t:=projected(e 6)h);[apply ArithmeticTermTowerBounds.height_monotone;lia|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma output_six G e h:le G(projected(e 6)h)(base e h).
Proof. apply ArithmeticDigitBounds.extend_left. Qed.
Lemma width_ren e h f:rn f(width e h)=width(act f e)(rn f h).
Proof. unfold width,Workspace.price,base,projected;rewrite ArithmeticTermTowerBounds.iterate_rename;
 cbn [rn];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma stage_ren e f:rn f(stage e)=stage(act f e).
Proof. unfold stage,FamilyPath.width;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma bill_ren h f:rn f(bill h)=bill(rn f h).
Proof. reflexivity. Qed.
