(** The negative ground order row in the canonical matrix can be paid by
    a single finite observation at cutoff S lo, for every hi above lo. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Ranks Typing DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRRelationTables.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFiniteData
 DirectRFiniteSpecialization DirectRFunctionalSeparation.
From Pi1Limits Require GroundDegreeShape GroundDegreeTableSize GroundDegreeObservationSize GroundDegreeWireSize
 GroundDegreeMarks GroundDegreeRawFamilies GroundDegreeCounter GroundDegreeObserverRank.
Import Codes DirectRKernel.Core Structural NegativeLogic FiniteData FiniteSpecialization FunctionalSeparation.
Unset Implicit Arguments.

Definition term hi lo:=GroundDegreeCounter.counter (2+lo)(LeAt(numeral hi)(numeral lo)).
Lemma typed hi lo (gt:lo<hi):Typed ε(term hi lo)(Neg(LeAt(numeral hi)(numeral lo))).
Proof.
 apply(GroundDegreeCounter.rejects _ _ (order_suffix(numeral hi)(numeral lo)) 6);
 [apply order_at_formation|apply order_observation_formation|apply order_observation_beta|];try apply Foundations.numeral_typed.
 eapply beta_trans;[apply order_numeral_suffix|].
 assert((Nat.min hi (S lo)<=?Nat.min lo (S lo))=false)by(apply Nat.leb_gt;lia).
 rewrite H;unfold RelationTables.entry;rewrite lift_closed_zero;reflexivity.
Qed.
Lemma rank hi lo:GroundDegreeShape.stamp(term hi lo)<=15.
Proof.
 unfold term;eapply Nat.le_trans;[apply GroundDegreeCounter.rank_limit|].
 unfold LeAt;cbn [GroundDegreeShape.stamp];rewrite GroundDegreeTableRank.lift.
 pose proof(GroundDegreeObserverRank.numeral_grade hi);pose proof(GroundDegreeObserverRank.numeral_grade lo).
 assert(GroundDegreeShape.stamp Order<=14)by(vm_compute;lia);lia.
Qed.
Definition budget hi lo:=let q:=2+lo in nodes Order+2+2*nodes zero+(hi+lo)*(1+nodes successor)
 +3+nodes top_proof+31*S(GroundDegreeTableSize.budget q+GroundDegreeObservationSize.law_budget q*nodes Bottom).
Lemma size hi lo:nodes(term hi lo)<=budget hi lo.
Proof.
 unfold term,budget;eapply Nat.le_trans;[apply GroundDegreeCounter.size_limit|].
 unfold LeAt;cbn [nodes];rewrite GroundDegreeTableSize.lift_size,!GroundDegreeObservationSize.numeral_size;lia.
Qed.
Theorem paid hi lo (gt:lo<hi):
 GroundDegreeRawFamilies.certified(term hi lo)(Neg(LeAt(numeral hi)(numeral lo)))31 /\ nodes(term hi lo)<=budget hi lo /\
 exists m,GroundDegreeMarks.labels ε (term hi lo)m /\ GroundDegreeMarks.lambda_max m<=31 /\
 GroundDegreeWireSize.volume m<=GroundDegreeWireSize.budget 31 (budget hi lo).
Proof.
 split;[apply(GroundDegreeRawFamilies.read _ _ 15 (rank hi lo)(typed hi lo gt))|].
 split;[apply size|apply(GroundDegreeWireSize.closed_wires _ _ _ _ (typed hi lo gt)(rank hi lo)(size hi lo))].
Qed.
Print Assumptions paid.
