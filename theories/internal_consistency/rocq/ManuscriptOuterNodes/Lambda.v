(** Route the physical abstraction branch of the bounded typing induction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptProbeTelescope Require WeakRows.
From ManuscriptPassLabels Require LabelViews CertificateLabels.
From ManuscriptPassDeletedRules Require LambdaWires.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings Recursion PassCases Introductions.
From ManuscriptOuterWalk Require Rules Answer Schema.
From ManuscriptOuterNodes Require Board Price Conversion LambdaTyping LambdaJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma old_ren a f:rn f(Price.old a)=Price.old(act f a).
Proof. apply(LabelViews.code_ren CAbstraction(Price.slots a)). Qed.
Lemma classifier_ren a f:rn f(LambdaTyping.classifier a)=LambdaTyping.classifier(act f a).
Proof. unfold LambdaTyping.classifier,prod,ap,TypingProgram.sort;rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma marks_ren a h f:rn f(LambdaTyping.marks a h)=LambdaTyping.marks(act f a)(rn f h).
Proof. unfold LambdaTyping.marks;rewrite LambdaWires.lam_ren,LambdaWires.grades_ren;reflexivity. Qed.
Lemma output_ren e a x y f:rename_formula f(LambdaJoin.output e a x y)=LambdaJoin.output(act f e)(act f a)(rn f x)(rn f y).
Proof. unfold LambdaJoin.output;rewrite Answer.result_ren,old_ren,LambdaWires.lam_ren,classifier_ren;reflexivity. Qed.
Record site G e a marks:Type:={
 models:derives G(HitTyping.models e);
 fund:derives G(RoundBudget.funding e);
 ih:derives G(Schema.past e(Price.old a));
 incoming:derives G(LambdaTyping.source e a marks);
 kids:LambdaTyping.before G e a;
 raw:LambdaTyping.guards G e a
}.
Arguments models {_ _ _ _} _.
Arguments fund {_ _ _ _} _.
Arguments ih {_ _ _ _} _.
Arguments incoming {_ _ _ _} _.
Arguments kids {_ _ _ _} _.
Arguments raw {_ _ _ _} _.
Lemma move G J f e a h(m:moves G J f)(st:site G e a h):site J(act f e)(act f a)(rn f h).
Proof.
 destruct st as [M F I O K R];constructor.
 - pose proof(m _ M)as z;rewrite HitTyping.models_ren in z;exact z.
 - pose proof(m _ F)as z;rewrite Conversion.funding_ren in z;exact z.
 - pose proof(m _ I)as z;rewrite Schema.past_ren,old_ren in z;exact z.
 - pose proof(m _ O)as z;unfold LambdaTyping.source in z|-*;rewrite Recursion.incoming_ren,old_ren,LambdaWires.lam_ren,classifier_ren in z;exact z.
 - pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m K)as z;rewrite WeakRows.child_ren in z by(cbn;auto 8);exact z.
 - pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m R)as z;rewrite WeakRows.raw_ren in z by(cbn;auto 8);exact z.
Qed.
Lemma choose G e a h b t l count x y (st:site G e a h)
 (lab:derives G(CertificateLabels.row(e 14)(e 15)(a 8)b))
 (pass:derives G(HitTyping.pass e(a 6)b t l count))
 (X:derives G(Eq(lam(a 5)t)x))(Y:derives G(Eq(LambdaTyping.marks a l)y)):
 derives G(LambdaJoin.output e a x y).
Proof.
 pose(sub:=and_intro _ _ _ (kids st 0 _ _ eq_refl)lab).
 pose(r:=Schema.child _ _ (Price.old a)(a 8)_ _ _ _ _ _ _ _ _ _ (models st)(ih st)
  (child_code G CAbstraction(Price.slots a)5 ltac:(cbn;lia))sub pass).
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ _ r);intros J f mv q b0 d ep rows;rewrite output_ren.
 pose(s:=move _ _ _ _ _ _ mv st).
 pose proof(mv _ pass)as P;rewrite Recursion.pass_ren in P.
 pose proof(mv _ X)as x0;pose proof(mv _ Y)as y0;cbn [rename_formula]in x0,y0;
 rewrite LambdaWires.lam_ren in x0;rewrite marks_ren in y0.
 unfold TypingProgram.extend in rows;rewrite !ArithmeticBinaryConstructors.binary_rename in rows.
 exact(LambdaJoin.write J _ _ _ _ _ _ _ _ _ _ _ _ _ (models s)(fund s)(incoming s)(kids s)(raw s)P rows x0 y0).
Qed.
Lemma descend G e a h b x y c(st:site G e a h)(label:derives G(CertificateLabels.row(e 14)(e 15)(a 8)b))
 (p:derives G(HitTyping.pass e(lam(a 5)(a 6))(LambdaTyping.marks a b)x y c))(pos:derives G(Le(Succ Zero)c)):
 derives G(LambdaJoin.output e a x y).
Proof.
 eapply(PassCases.lambda G e(a 5)(a 6)_ b x y c _ (models st)p pos);intros J f mv t l j pp X Y.
 rewrite output_ren;pose(s:=move _ _ _ _ _ _ mv st).
 pose proof(mv _ label)as L;unfold CertificateLabels.row in L;rewrite fact_rename in L.
 rewrite LambdaWires.grades_ren in Y.
 exact(choose _ _ _ _ _ _ _ _ _ _ s L pp X Y).
Qed.
Theorem abstraction:Rules.positive intro_lam.
Proof.
 intros G e a h x y c;cbv zeta;intros m F I old pass K R pos.
 pose(st:={|models:=m;fund:=F;ih:=I;incoming:=old;kids:=K;raw:=R|}:site G e a h).
 change(derives G(LambdaJoin.output e a x y)).
 eapply(LabelViews.lambda _ _ _ (a 3)(a 4)(a 5)(a 6)(a 7)(a 8)h _ (Settings.old_labels _ _ m)(and_right _ _ _ old)).
 intros J f mv b child tag;rewrite output_ren.
 change(derives G(HitTyping.pass e(lam(a 5)(a 6))h x y c))in pass.
 pose proof(mv _ pass)as P;rewrite Recursion.pass_ren,LambdaWires.lam_ren in P.
 exact(descend J _ _ _ b _ _ _ (move _ _ _ _ _ _ mv st)child
  (Introductions.pass_inputs _ _ _ _ _ _ _ _ _ P(eq_reflexivity _ _)(symmetry _ _ _ tag))(mv _ pos)).
Qed.
Print Assumptions abstraction.
