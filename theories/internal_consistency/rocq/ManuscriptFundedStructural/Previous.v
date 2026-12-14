(** Recover the bounded tape of the actual predecessor context. The short
    tape is a remainder of the current tape at its unchanged digit width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules ArithmeticFiniteComprehension ArithmeticLambdaWorkerProfile
 ArithmeticBoundedDigitSubstitution ArithmeticCallBounds ArithmeticClauseInvariant ArithmeticFiniteSetActions.
From ManuscriptFundedStructural Require Last Prefix Peel.
From ManuscriptCutScope Require Tip.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptFormationGraph Require CutFrames CutSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Theorem shorten G mode e T base k x j v a b Z
 (path:derives G(CutSpine.path mode e T base k x))(eq:derives G(Eq(Succ j)k))
 (seen:derives G(Last.point e T j a))(link:derives G(CutSpine.link mode e v j a b))
 (use:forall J f,mv G J f->forall U,derives J(CutSpine.path mode(act f e)U(rn f base)(rn f j)(CutSpine.tip(act f v)))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(rr:=and_right _ _ _(and_left _ _ _ path));pose(root:=and_left _ _ _ rr);pose(lines:=and_left _ _ _(and_right _ _ _ rr)).
 pose(before:=right_equality _ _ _ _ eq(reflexive G(Succ j))).
 pose(dg:=ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _(and_left _ _ _(and_right _ _ _ link))seen).
 pose(known:=Last.classify G mode e T k j base(CutSpine.tip v)root lines dg(ArithmeticCallBounds.forget_successor _ _ _ before)).
 pose(short:=ArithmeticPrefixRules.restrict G _ (Succ j)k lines before).
 eapply(Prefix.divide G T(CutSpine.word e)j Z);intros J f m U q cap split;apply(use J f m U).
 pose proof(m _ known)as c;rewrite Last.class_ren,Last.tip_ren in c.
 pose proof(m _ root)as r;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in r.
 pose proof(m _ dg)as d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,Last.tip_ren in d.
 pose proof(m _ short)as l;change(derives J(rename_formula f(rows(CutSpine.edge_code mode)T(CutSpine.word e)(Succ j)e)))in l;rewrite rows_ren in l.
 apply and_intro;[|exact c];unfold intact;rewrite <-Last.word_ren;apply and_intro;[exact cap|].
 apply and_intro;[eapply ArithmeticLambdaWorkerProfile.low_digit;[exact split|apply zero|exact r]|].
 apply and_intro;[exact(Prefix.rows_low _ _ _ _ _ _ _ _ split l)|].
 eapply ArithmeticLambdaWorkerProfile.low_digit;[exact split|apply reflexive|exact d].
Qed.
Definition frame (w v:env) j:env:=fun i=>match i with 0=>v 0|1=>v 1|2=>v 2|3=>v 3|4=>v 4|5=>j|_=>w i end.
Lemma restore G mode e w T seed j v U (hist:derives G(CutFrames.traces mode e w T seed))
 (prefix:derives G(CutSpine.path mode e U(CutSpine.tip(Peel.start mode e w))j(CutSpine.tip v))):
 derives G(CutFrames.traces mode e(frame w v j)U seed).
Proof. destruct mode;[exact(and_intro _ _ _ (and_left _ _ _ hist)prefix)|].
 pose(r:=and_right _ _ _ hist);pose(t:=and_right _ _ _ r).
 exact(and_intro _ _ _ (and_left _ _ _ hist)(and_intro _ _ _(and_left _ _ _ r)(and_intro _ _ _(and_left _ _ _ t)prefix))).
Qed.
Print Assumptions shorten.
