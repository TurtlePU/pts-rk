(** External specification of the supplied-tower domain. Traces retain every
    entry, independently of source acceptance. These metatheorems do not yet
    construct a PTS domain predicate or internal arithmetic closure proofs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
Import ListNotations.
Module PositiveNormalizationTowerDomain.
Inductive trace : nat -> nat -> list nat -> Prop :=
| start : trace 0 2 [2]
| extend h B xs : trace h B xs -> trace (S h) (2^B) (xs++[2^B]).

Lemma trace_value h B xs : trace h B xs -> B=tower h 2.
Proof. intro H;induction H;cbn[tower];congruence. Qed.
Lemma trace_length h B xs : trace h B xs -> length xs=S h.
Proof. intro H;induction H;cbn;[reflexivity|rewrite app_length;cbn;lia]. Qed.
Lemma standard_trace h : exists B xs,trace h B xs.
Proof.
 induction h as[|h[B[xs H]]].
 - exists 2,[2];constructor.
 - exists (2^B),(xs++[2^B]);constructor;exact H.
Qed.

Lemma trace_prefix h B xs : trace h B xs -> forall k,k<=h ->
 exists C ys zs,trace k C ys /\ xs=ys++zs.
Proof.
 intro H;induction H as[|h B xs H IH];intros k HK.
 - assert(k=0)by lia;subst;exists 2,[2],[];split;[constructor|reflexivity].
 - destruct(Nat.eq_dec k(S h))as[->|HN].
   + exists (2^B),(xs++[2^B]),[];split;[constructor;exact H|now rewrite app_nil_r].
   + destruct(IH k ltac:(lia))as[C[ys[zs[HC HE]]]].
     exists C,ys,(zs++[2^B]);split;[exact HC|rewrite HE,app_assoc;reflexivity].
Qed.

Theorem restrict_trace h B xs k :trace h B xs -> k<=h ->
 exists C ys zs,trace k C ys /\ xs=ys++zs /\ C<=B.
Proof.
 intros H HK;destruct(trace_prefix h B xs H k HK)as[C[ys[zs[HC HE]]]].
 exists C,ys,zs;repeat split;try assumption.
 rewrite(trace_value k C ys HC),(trace_value h B xs H).
 apply tower_height_monotone;exact HK.
Qed.

Theorem trace_resource p B xs k R :trace (p/2) B xs ->
 k<=p/2 ->R<=tower k 2 ->R<=B.
Proof.
 intros H HK HR;rewrite(trace_value (p/2) B xs H).
 eapply Nat.le_trans;[exact HR|apply tower_height_monotone;exact HK].
Qed.

Definition admitted p :=exists B xs,trace (p/2) B xs.
Theorem standard_admitted p :admitted p.
Proof. apply standard_trace. Qed.
Theorem admitted_downward p q :q<=p ->admitted p ->admitted q.
Proof.
 intros HQ[B[xs H]].
 destruct(restrict_trace (p/2) B xs(q/2)H ltac:(apply Nat.div_le_mono;lia))
 as[C[ys[zs[HC _]]]];exists C,ys;exact HC.
Qed.
End PositiveNormalizationTowerDomain.
Print Assumptions PositiveNormalizationTowerDomain.restrict_trace.
Print Assumptions PositiveNormalizationTowerDomain.standard_admitted.
Print Assumptions PositiveNormalizationTowerDomain.admitted_downward.
Print Assumptions PositiveNormalizationTowerDomain.trace_resource.
