(** Source syntax establishes the uniform caps before a typing certificate
    is read. The tests below additionally produce original derivations. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import RedexRanks.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegree GroundDegreeMarks GroundDegreeObservation
 GroundDegreeShape GroundDegreeObserverRank GroundDegreeBoundedRealizer GroundDegreeBoundedRank.
Import Codes.
Unset Implicit Arguments.

Definition certified (t T:Term nat 0) d :=
 Core.Typed ε t T /\ bounded ε t d /\ RedexBound ε t d /\
 exists m,labels ε t m /\ lambda_max m<=d.
Lemma read t T c : stamp t<=c -> Core.Typed ε t T -> certified t T (S(c+c)).
Proof.
 intros static typed;pose proof(GroundDegreeShape.raw t T static typed) as bound.
 destruct(mark_original _ _ _ ltac:(constructor) typed) as [m lab].
 split;[exact typed|split;[exact bound|split;[exact(semantic _ _ _ _ (proj2 bound))|]]].
 exists m;split;[exact lab|eapply label_bound;[exact lab|apply inside_live;exact(proj2 bound)]].
Qed.
Theorem r3_stamp m n : stamp(neq m n)<=15.
Proof. apply upper_eq. Qed.
Theorem r4_stamp n : stamp(bounded_term n)<=22.
Proof. apply GroundDegreeBoundedRank.full. Qed.
Example interior_pair : certified (neq 2 3) (R3 2 3) 31.
Proof. apply(read _ _ 15 (r3_stamp 2 3));RkCheck.certify_with 256. Qed.
Example interior_cut : certified (bounded_term 2) (R4 2) 45.
Proof. apply(read _ _ 22 (r4_stamp 2));RkCheck.certify_with 256. Qed.
Print Assumptions interior_pair.
Print Assumptions interior_cut.
