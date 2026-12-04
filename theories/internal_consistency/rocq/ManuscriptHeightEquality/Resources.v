(** The tower pays for a measured source deduction in any funded original
    checker, including a receiver containing newly constructed formations. *)
From Stdlib Require Import List.
From ManuscriptFormationHeight Require Depth.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require Midpoint ProductSites PriorOccurrence SourceAmbient SourceDigit.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPassSize Require SourceSlots.
From ManuscriptSourceCoherence Require UntaggedRows SubstituteState.
From ManuscriptUntaggedErasure Require Window.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticBoundedDigitSubstitution
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticDomainSyntax ArithmeticSubstitutionComposition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation segment:=ArithmeticTowerSyntax.segment.
Definition data (e:nat->term):=And(raw(e 0)(e 1))
 (And(Depth.model(e 18)(e 19))(And(segment(e 11)(e 12)(e 13)(e 14))
 (And(Le(Occurrence.position e(e 8))(e 11))(And(ProductSites.ready(Occurrence.sites e))
 (And(SourceAmbient.initial e)(SourceAmbient.room e)))))).
Lemma data_sub e s:subst_formula s(data e)=data(RoundLogic.mapped(st s)e).
Proof.
 unfold data,SourceAmbient.initial,SourceAmbient.room;cbn[subst_formula].
 rewrite ArithmeticHornModelSubstitution.original_model_subst,Depth.model_sub,ArithmeticTowerRowSyntax.segment_subst,
 SourceAmbient.ready_sub,ArithmeticBoundedDigitSubstitution.bounded_digit_subst,!Occurrence.pos_sub.
 unfold Midpoint.fee;rewrite Window.width_sub,UntaggedRows.width_sub.
 reflexivity.
Qed.
Lemma data_ren e f:rename_formula f(data e)=data(act f e).
Proof.
 rewrite <-ArithmeticDomainSyntax.variables_substitution,data_sub.
 unfold data,SourceAmbient.initial,SourceAmbient.room,Occurrence.position,Occurrence.sites,RoundLogic.mapped,act;
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity.
Qed.
Definition original G e (F:derives G(data e)):=and_left _ _ _ F.
Definition depth G e (F:derives G(data e)):=and_left _ _ _ (and_right _ _ _ F).
Definition tower G e (F:derives G(data e)):=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F)).
Definition last G e (F:derives G(data e)):=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
Definition fixed G e (F:derives G(data e)):=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
Theorem at_source G e (F:derives G(SourceAmbient.data e))(M:derives G(Depth.model(e 18)(e 19))):
 derives G(data e).
Proof.
 pose(frame:=and_left _ _ _ F).
 apply and_intro;[exact(and_left _ _ _ frame)|].
 apply and_intro;[exact M|]. apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ frame)))|].
 apply and_intro;[|exact(and_right _ _ _ F)].
 exact(PriorOccurrence.inside G e (Succ(e 8)) frame (reflexive _ _)).
Qed.
Print Assumptions at_source.
