From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticSourceStageSelection ArithmeticCallArguments ArithmeticDomainSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptOperandScope Require Classifier.
From ManuscriptOperandWalk Require Import WalkCalls Parts Readings.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:= (mapped(rn f)).
Definition rule(binder:bool):=if binder then intro_lam else elim_app.
Definition mode(binder:bool):=if binder then LamNode else AppNode.
Definition subject_fields (binder:bool)(p a w v:env):=let q:=mode binder in
 And(Eq(w 5)(binary(tag q)(v 0)(v 1)))
 (And(graph(p 6)(p 7)(w 1)(a(if binder then 5 else 7))(v 0))
 (graph(p 6)(p 7)(next q(w 1))(a(if binder then 6 else 8))(v 1))).
Lemma subject_natural b:natural(subject_fields b).
Proof. destruct b;intros p a w v f;unfold subject_fields;cbn[rename_formula];rewrite binary_rename,!graph_ren;reflexivity. Qed.
Lemma subject b:reader(rule b)(subject_fields b).
Proof. intros G p a w Z t;intro use;pose(sm:=shift_raw _ _(base _ _(funds(services(origin t))))).
 eapply(Parts.split G(mode b)(p 6)(p 7)(w 1)(a(if b then 5 else 7))(a(if b then 6 else 8))(w 5)Z sm).
 - destruct b;exact(WalkCalls.subject t).
 - intros J f m l r eq L R;apply(use J f m(fun i=>nth i[l;r]Zero));unfold subject_fields;repeat first[exact eq|exact L|exact R|apply and_intro].
Qed.
Definition classifier_fields(binder:bool)(p a w v:env):=let B:=a(if binder then 7 else 6) in let P:=prod(a 3)(a 4)(v 0)(v 1) in
 And(graph(p 6)(p 7)(w 1)(a 5)(v 0))(And(graph(p 6)(p 7)(Succ(w 1))B(v 1))
 (if binder then Eq(w 7)P else graph(p 6)(p 7)(w 1)(prod(a 3)(a 4)(a 5)B)P)).
Lemma classifier_natural b:natural(classifier_fields b).
Proof. destruct b;intros p a w v f;unfold classifier_fields;cbn[rename_formula];rewrite !graph_ren,!prod_ren;reflexivity. Qed.
Lemma lambda_classifier:reader intro_lam(classifier_fields true).
Proof.
 intros G p a w Z t use;pose(sm:=shift_raw _ _(base _ _(funds(services(origin t))))).
 eapply(Parts.product G _ _ _ (a 3)(a 4)(a 5)(a 7)(w 7)_ sm(classifier t)).
 intros J f m A B shape l r;apply(use J f m(fun i=>nth i[A;B]Zero));unfold classifier_fields;repeat first[exact l|exact r|exact shape|apply and_intro].
Qed.
Lemma application_classifier:reader elim_app(classifier_fields false).
Proof.
 intros G p a w Z t use;pose(S:=services(origin t));pose(F:=funds S);pose(kn:=and_left _ _ _(context t)).
 pose(op:=recursive(origin t)0 _ _ eq_refl).
 eapply(Classifier.shifted G(bank p)(a 0)(a 1)(a 2)(a 9)(a 7)(prod(a 3)(a 4)(a 5)(a 6))(a 13)(w 1)_ F kn op).
 intros J f m P sh sc;rewrite prod_ren in sh.
 pose(tt:=moved _ _ _ _ _ _ _ m t);pose(sm:=shift_raw _ _(base _ _(funds(services(origin tt))))).
 eapply(Parts.product J _ _ _ _ _ _ _ P _ sm sh);intros K g mg A B eq l r.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(ij:=fun i=>g(f i)).
 pose proof(mg _ sh)as s;rewrite graph_ren,prod_ren in s.
 apply(use K ij(ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)(fun i=>nth i[A;B]Zero)).
 unfold classifier_fields;cbv beta iota zeta delta [mapped WalkState.bank Source.bank] in l,r,s,eq;repeat rewrite rename_term_comp in l;repeat rewrite rename_term_comp in r;repeat rewrite rename_term_comp in s;repeat rewrite rename_term_comp in eq.
 apply and_intro;[exact l|apply and_intro;[exact r|]].
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity|exact eq|exact s].
Qed.
