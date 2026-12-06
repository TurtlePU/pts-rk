(** A raw operand of height r may be shifted under at most h successive
    old constructors. One root reserve covers its actual erasure at every
    such visit as well as the signed substitution through the remaining key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticNumeralDeductions ArithmeticSuccessorDeductions ArithmeticProductComparison ArithmeticMultiplicationOrder
 ArithmeticMultiplicationLaws.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double Physical Renewal.
From ManuscriptPricedErasure Require Price Erasure.
From ManuscriptPricedLift Require Profile.
From ManuscriptApplicationPrice Require Clocks Prices.
From ManuscriptRetainedEntry Require Credit View.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunctionViews.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation steps:=Storage.steps.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation erase:=ManuscriptPricedErasure.Price.height.
Definition padded r h:=steps 136(erase(Add r h)).
Definition reserve r h:=Double.score(padded r h)h.
Definition extra(w:env) r d h:=And(Le(w 5)(Q r))(Le(reserve r h)d).
Lemma bounded_extra w r d h:bounded(extra w r d h).
Proof. apply bounded_and;apply bounded_le. Qed.
Lemma extra_ren w r d h f:rename_formula f(extra w r d h)=
 extra(mapped(rename_term f)w)(rename_term f r)(rename_term f d)(rename_term f h).
Proof. reflexivity. Qed.
Lemma extra_sub w r d h f:subst_formula f(extra w r d h)=
 extra(mapped(subst_term f)w)(subst_term f r)(subst_term f d)(subst_term f h).
Proof. reflexivity. Qed.

Lemma expanded G r h:derives G(Eq(erase(Add r h))(Add(erase r)(Mul(numeral 256)h))).
Proof.
 unfold erase;eapply transitivity;[apply multiplication_right,symmetry,ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticMultiplicationLaws.distribute_right.
Qed.
Lemma raw_le G r h:le G r(padded r h).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right with(t:=h)|].
 exact(transitive _ _ _ _ (ManuscriptPricedErasure.Price.below G(Add r h))(Physical.steps_grow 136 G _)).
Qed.
Lemma application G w r d h (strong:derives G(extra w r d h)):derives G(Clocks.extra w r d h).
Proof.
 apply and_intro;[exact(and_left _ _ _ strong)|].
 eapply transitive;[apply Clocks.start|];eapply transitive;[unfold reserve,padded,Double.score;apply ArithmeticAdditionOrder.left_monotone,Physical.steps_mono|exact(and_right _ _ _ strong)].
 exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G r h)(ManuscriptPricedErasure.Price.below G(Add r h))).
Qed.
Definition stronger:=application.
Lemma mono G r k h (low:le G k h):le G(reserve r k)(reserve r h).
Proof.
 unfold reserve,padded,Double.score.
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,Physical.steps_mono,
 ArithmeticMultiplicationOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionOrder.right_monotone;exact low|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone;exact low.
Qed.
Lemma predecessor G h j (pred:derives G(Eq h(Succ j))):le G j h.
Proof. eapply right_equality;[apply symmetry;exact pred|apply successor_right,reflexive]. Qed.
Lemma same G(w w':env)r d h j (active:w' 5=w 5)(strong:derives G(extra w r d h))(pred:derives G(Eq h(Succ j))):
 derives G(extra w' r d j).
Proof. apply and_intro;[rewrite active;exact(and_left _ _ _ strong)|].
 exact(transitive _ _ _ _ (mono _ _ _ _(predecessor _ _ _ pred))(and_right _ _ _ strong)). Qed.
Lemma under_binder G r h j (pred:derives G(Eq h(Succ j))):le G(reserve(Succ r)j)(reserve r h).
Proof.
 assert(conserve:derives G(Eq(Add(Succ r)j)(Add r h))).
 { eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|].
   eapply transitivity;[apply symmetry,arithmetic,addition_successor|apply addition_right,symmetry,pred]. }
 unfold reserve,padded,Double.score.
 eapply left_equality;[apply addition_left;do 136 apply successor;apply multiplication_right,successor,symmetry,conserve|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone;exact(predecessor _ _ _ pred).
Qed.
Theorem lambda G p a w t r d h j i (site:View.data G p a w t)
 (strong:derives G(extra w r d h))(pred:derives G(Eq h(Succ j))):
 derives G(extra(Credit.state a w t i)(Succ r)(Succ d)j).
Proof.
 pose(next:=Prices.lambda _ _ _ _ _ _ _ _ _ i site(application _ _ _ _ _ strong)pred).
 apply and_intro;[exact(and_left _ _ _ next)|].
 apply successor_right;exact(transitive _ _ _ _ (under_binder _ _ _ _ pred)(and_right _ _ _ strong)).
Qed.

Theorem erased G W R V H w z r d h
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (code:derives G(ErasureFunctionViews.erases V H(w 1)(w 5)z))(strong:derives G(extra w r d h)):
 le G z(Q(erase r)).
Proof. exact(Erasure.bound _ _ _ _ _ _ _ _ _ raw six code(and_left _ _ _ strong)). Qed.
Lemma limit G r h:le G(Profile.limit(erase r)h)(Q(reserve r h)).
Proof.
 apply Double.mono;eapply transitive;[|apply Double.operand].
 unfold Profile.base,padded.
 eapply transitive;[apply Physical.steps_mono,ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.left_monotone;
 exact(ArithmeticNumeralDeductions.order 256 16 ltac:(lia) G)|].
 eapply transitive;[apply Renewal.step_count with(j:=136);lia|].
 eapply right_equality;[do 136 apply successor;apply symmetry,expanded|apply reflexive].
Qed.
Theorem signed G w r d h j (strong:derives G(extra w r d h))(pred:derives G(Eq h(Succ j))):
 le G(Profile.limit(erase r)j)(Q d).
Proof. eapply transitive;[apply limit|];apply Double.mono.
 exact(transitive _ _ _ _ (mono _ _ _ _(predecessor _ _ _ pred))(and_right _ _ _ strong)). Qed.
Print Assumptions application.
Print Assumptions lambda.
Print Assumptions erased.
Print Assumptions signed.
