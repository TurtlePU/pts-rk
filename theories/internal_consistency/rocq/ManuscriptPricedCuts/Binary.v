(** Two physical pair layers in each raw binary constructor.  Spending
    both at once leaves the same score used for old application tickets. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticEquality ArithmeticDomainSyntax
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticCallSyntax ArithmeticNumeralDeductions.
From ManuscriptPassCertificateCost Require Double Nested Physical.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation score:=Double.score.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation steps:=Storage.steps.

Lemma levels G tag a b h Z (price:derives G(Le(binary tag a b)(Q h)))
 (use:forall J f,mv G J f->forall t,derives J(Eq(rn f h)(Succ(Succ t)))->
  derives J(Le(rn f a)(Q t))->derives J(Le(rn f b)(Q t))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Nested.peel G h (atom tag)(pair_term a b) Z price).
 intros J f m s eq1 tag_price inner;rewrite ArithmeticCallSyntax.pair_rename in inner.
 eapply(Nested.peel J s (rn f a)(rn f b) _ inner).
 intros I g v t eq2 la lb;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !ArithmeticEquality.rename_term_comp in la,lb.
 apply(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m v)t);try assumption.
 pose proof(v _ eq1)as eq;cbn [rename_formula rename_term] in eq;rewrite ArithmeticEquality.rename_term_comp in eq.
 eapply transitivity;[exact eq|apply successor,eq2].
Qed.

Lemma two_steps G d t:derives G(Eq(score d(Succ(Succ t)))(steps 14(score(Succ(Succ d))t))).
Proof.
 eapply transitivity;[apply Double.step|].
 unfold steps;cbn [Storage.steps];do 7 apply successor;apply Double.step.
Qed.
Lemma rebuild G tag d t x y
 (left:derives G(Le x(Q(score(Succ(Succ d))t))))
 (right:derives G(Le y(Q(score(Succ(Succ d))t)))):
 derives G(Le(binary tag x y)(Q(score d(Succ(Succ t))))).
Proof.
 eapply right_equality;[unfold Double.ceiling;do 2 apply exponential;apply symmetry,two_steps|].
 apply Double.join.
 - eapply transitive;[|exact(Double.bump 4 G(steps 3(score(Succ(Succ d))t)))].
   eapply transitive;[|apply Double.tiny].
   unfold atom;apply ArithmeticNumeralDeductions.order;pose proof(tag_bound tag);lia.
 - apply Double.join;assumption.
Qed.
Print Assumptions levels.
Print Assumptions rebuild.
