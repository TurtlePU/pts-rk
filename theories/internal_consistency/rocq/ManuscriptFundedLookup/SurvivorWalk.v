(** Two conditional context rows suffice to replay all surviving lookups. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require SurvivorBank SurvivorData SurvivorStep Tape Digit Coordinates.
From ManuscriptPassTelescope Require LookupBanks Survivors SurvivorLift.
From ManuscriptCutContext Require Path.
From ManuscriptCutTip Require Scoped Step.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticContextSuccessorView ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation r:=LookupBanks.rows. Local Abbreviation ext:=(binary GExtend). Local Abbreviation n:=SurvivorData.n.
Local Ltac get H j:=SurvivorBank.get_at H j.
Lemma extend G e p i v x y (bank:derives G(SurvivorBank.facts e p))(edge:derives G(CutSpine.link true e v i x y))
 (old:derives G(SurvivorData.point p v i))
 (src:derives G(r p 0 Context[Succ(n p(Succ i));ext(v 1)(v 10)]))
 (dst:derives G(r p 6 Context[n p(Succ i);ext(v 3)(v 11)])):
 derives G(Survivors.mapped p (Succ i)(ext(v 1)(v 10))(ext(v 3)(v 11))(v 9)).
Proof.
 pose(clk:=SurvivorStep.clock G p i).
 pose(s:=two_equal _ _ _ _ _ _ _ _ (ArithmeticEquality.successor _ _ _ clk)(eq_reflexivity _ _)src).
 pose(t:=two_equal _ _ _ _ _ _ _ _ clk(eq_reflexivity _ _)dst).
 pose(site:=SurvivorStep.site G e p v i x y bank edge(and_left _ _ _ old)s t).
 pose(prev:=and_right _ _ _ old).
 pose(oc:=ArithmeticContextSuccessorView.children G _ _ _ _ _ ltac:(get bank 0)s).
 pose(dc:=ArithmeticContextSuccessorView.children G _ _ _ _ _ ltac:(get bank 3)t).
 exact(SurvivorLift.extend G p _ _ _ _ _ _ _ _ (SurvivorBank.unpack _ _ _ bank)site
  (imp_elim _ _ _ (imp_elim _ _ _ prev(and_left _ _ _ oc))(and_left _ _ _ dc))).
Qed.
Lemma advance:Tape.advance true SurvivorBank.given SurvivorData.test.
Proof.
 intros G e p i v x y bank cap edge prev;rewrite SurvivorData.literal in prev|-*;apply and_intro.
 - exact(SurvivorStep.lift _ _ _ _ _ _ _ bank cap edge(and_left _ _ _ prev)).
 - apply imp_intro,imp_intro.
   exact(extend _ e p i v x y (under _ _ _ (under _ _ _ bank))(under _ _ _ (under _ _ _ edge))
    (under _ _ _ (under _ _ _ prev))(under _ _ _(here _ _))(here _ _)).
Qed.
Theorem run G e p w T seed
 (bank:derives G(SurvivorBank.facts e p))(geo:derives G(CutFrames.geometry e))
 (scope:derives G(r p 0 Scope[p 13;e 16]))(cap:derives G(Le(w 5)(e 1)))(trace:derives G(CutFrames.traces true e w T seed)):
 derives G(SurvivorData.point p w(w 5)).
Proof.
 rewrite <-(SurvivorData.literal p w(w 5)).
 eapply(Tape.walk _ true SurvivorBank.given SurvivorData.test e p T(w 5)(CutAppBase.base e)w SurvivorData.small
  (Coordinates.respects _)advance bank).
 - eapply Path.root_price;[exact(and_left _ _ _ geo)|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))) ].
 - exact cap.
 - exact(and_right _ _ _ trace).
 - rewrite SurvivorData.literal;apply and_intro.
   + eapply SurvivorStep.account_equal;[apply ArithmeticEquality.symmetry,arithmetic,addition_zero|].
     exact(Scoped.root G(p 0)(p 1)(p 12)(p 13)(e 16)ltac:(get bank 0)ltac:(get bank 13)scope).
   + apply imp_intro,imp_intro,under,under.
     exact(Survivors.initial G p(e 13)(e 14)(e 16)(SurvivorBank.unpack _ _ _ bank)).
Qed.
Print Assumptions run.
