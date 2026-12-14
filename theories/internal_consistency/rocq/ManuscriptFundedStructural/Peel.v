(** The active tape either starts at the context seed or has a last
    binder edge. Both endpoints below are digits of that same tape. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryTraversal ArithmeticDiscreteOrder ArithmeticInductionSyntax
 ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticTypedSourceApplicationRules ArithmeticPairDeductions.
From ManuscriptFundedStructural Require Last Prefix.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedVisit Require Live.
From ManuscriptCutScope Require Tip.
From ManuscriptCutTip Require TipState Step.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase CutAppTips.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition start (mode:bool)e w:=if mode then CutAppBase.base e else CutAppTips.borrowed e w.
Lemma active G mode e w T seed (tr:derives G(CutFrames.traces mode e w T seed)):
 derives G(CutSpine.path mode e T(CutSpine.tip(start mode e w))(w 5)(CutSpine.tip w)).
Proof. destruct mode;[exact(and_right _ _ _ tr)|exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ tr)))]. Qed.
Lemma base_context G mode e w T seed y (tr:derives G(CutFrames.traces mode e w T seed))
 (eq:derives G(Eq(CutSpine.tip w)(CutSpine.tip(start mode e w))))(out:derives G(Eq y(cj(w 2)(w 3)))):derives G(Eq seed y).
Proof.
 pose(a:=fun i h=>TipState.coordinate G w(start mode e w)i h eq).
 eapply ArithmeticEquality.transitivity;[|apply ArithmeticEquality.symmetry;exact out].
 eapply ArithmeticEquality.transitivity with (t:=cj(start mode e w 2)(start mode e w 3));[destruct mode;exact(and_left _ _ _ tr)|].
 change(derives G(Eq(binary GEmpty((start mode e w) 2)((start mode e w) 3))(binary GEmpty(w 2)(w 3)))).
 apply ArithmeticBinaryConstructors.binary_equal;apply ArithmeticEquality.symmetry;apply a;lia.
Qed.
Lemma cases G mode e T base k x Z (walk:derives G(CutSpine.path mode e T base k x))
 (root:derives (Eq x base::G) Z)
 (step:forall J f,mv G J f->forall j v a b,derives J(Eq(Succ j)(rn f k))->
   derives J(Last.point(act f e)(rn f T)j a)->derives J(Eq b(rn f x))->
   derives J(CutSpine.link mode(act f e)v j a b)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(r:=and_right _ _ _(and_left _ _ _ walk)).
 pose(start0:=and_left _ _ _ r);pose(tail:=and_right _ _ _ r);pose(lines:=and_left _ _ _ tail);pose(last0:=and_right _ _ _ tail).
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete G Zero k(zero _ _))| |].
 - eapply imp_elim;[apply under,imp_intro,root|].
   eapply ArithmeticNormalHistoryTraversal.digit_unique;[apply under,last0|].
   eapply ArithmeticNormalHistoryTraversal.digit_index;[apply here|apply under,start0].
 - eapply(Payment.open_clock _ k _ (Payment.positive _ _ (here _ _))).
   intros J f j m pred;assert(m0:mv G J f)by(intros A H;apply m,under,H).
   pose proof(m0 _ walk)as path;rewrite Tip.path_ren in path.
   pose(rr:=and_right _ _ _(and_right _ _ _(and_left _ _ _ path))).
   pose(end0:=ArithmeticNormalHistoryTraversal.digit_index _ _ _ _ _ _(ArithmeticEquality.symmetry _ _ _ pred)(and_right _ _ _ rr)).
   eapply(Last.last J mode(act f e)(rn f T)j(rn f k)(rn f x)_ (and_left _ _ _ rr)end0
     (right_equality _ _ _ _ pred(reflexive _ _))).
   intros K l ml v a b _ seen eq link;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply(step K(fun i=>l(f i))(Live.compose _ _ _ _ _ m0 ml)(rn l j)v a b).
   + pose proof(ml _ pred)as p;cbn [rename_formula rename_term]in p;rewrite ArithmeticEquality.rename_term_comp in p;exact p.
   + unfold Last.point,CutSpine.word,ManuscriptArithmeticPass.Workspace.price,act,mapped in seen|-*;repeat rewrite ArithmeticEquality.rename_term_comp in seen;exact seen.
   + rewrite ArithmeticEquality.rename_term_comp in eq;exact eq.
   + erewrite <-Last.link_ext;[exact link|intro;apply ArithmeticEquality.rename_term_comp].
Qed.
Print Assumptions cases.
