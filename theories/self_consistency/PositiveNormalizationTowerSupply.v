(** External numerical specification for reusing an ambient tower supply.
    Restriction keeps the SAME trace and endpoint. No prefix extraction is
    needed for resource use; it remains useful for comparison with the older
    exact-height specification. No native closure is inferred from Nat here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import PositiveNormalizationTowerDomain
 PositiveNormalizationSuppliedTower.
Module PositiveNormalizationTowerSupply.
Import PositiveNormalizationTowerDomain.PositiveNormalizationTowerDomain
 PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower.

Definition cap h:=2*h+1.
Lemma cap_iff p h:p<=cap h <->p/2<=h.
Proof.
 pose proof(Nat.div_mod p 2 ltac:(lia))as E.
 pose proof(Nat.mod_upper_bound p 2 ltac:(lia))as H.
 unfold cap;lia.
Qed.
Definition supplied p h B xs:=p<=cap h /\ trace h B xs.
Definition admitted p:=exists h B xs,supplied p h B xs.

Theorem restrict_supply p q h B xs:q<=p ->supplied p h B xs ->supplied q h B xs.
Proof. unfold supplied;intros H[HP HT];split;[lia|exact HT]. Qed.
Theorem exact_supply p B xs:trace(p/2)B xs ->supplied p(p/2)B xs.
Proof. intro H;split;[apply cap_iff;reflexivity|exact H]. Qed.
Theorem exact_height_comparison p:
 admitted p <->PositiveNormalizationTowerDomain.PositiveNormalizationTowerDomain.admitted p.
Proof.
 split.
 - intros[h[B[xs[HP HT]]]];apply cap_iff in HP.
   destruct(restrict_trace h B xs(p/2)HT HP)as[C[ys[zs[HC _]]]];exists C,ys;exact HC.
 - intros[B[xs H]];exists(p/2),B,xs;apply exact_supply;exact H.
Qed.
Theorem standard_supply p:admitted p.
Proof. apply exact_height_comparison,standard_admitted. Qed.

Theorem supplied_tower p h B xs:supplied p h B xs ->tower(p/2)2<=B.
Proof.
 intros[HP HT];rewrite(trace_value h B xs HT).
 apply tower_height_monotone,cap_iff;exact HP.
Qed.
Theorem restrict_resource p q h B xs k R:
 supplied p h B xs ->q<=p ->k<=q/2 ->R<=tower k 2 ->R<=B.
Proof.
 intros H Hq Hk HR;eapply Nat.le_trans;[exact HR|].
 eapply Nat.le_trans;[apply tower_height_monotone;exact Hk|].
 apply(supplied_tower q h B xs),(restrict_supply p q h B xs);assumption.
Qed.

(** The fixed exceptional bound is shared by ALL restrictions and does
    not depend on a successful computation or on a selected prefix. *)
Definition finite_allowance a b:=tower(cubic_height a b(length_threshold a b))2.
Definition budget a b B:=Nat.max B(finite_allowance a b).
Theorem full_resource_bound a b N L p h B xs R:
 supplied p h B xs ->R<=tower(cubic_height a b N)2 ->N<=L ->2^(L-1)<=p ->
 R<=budget a b B.
Proof.
 intros HS HR HN HL;unfold budget;destruct(Nat.le_gt_cases(length_threshold a b)L)as[HT|HT].
 - eapply Nat.le_trans;[eapply supplied_tower_bounds;[exact HR|exact HN|exact HT|exact HL|eapply supplied_tower;exact HS]|apply Nat.le_max_l].
 - eapply Nat.le_trans;[eapply finite_length_bound;[exact HR|exact HN|exact HT]|apply Nat.le_max_r].
Qed.
Theorem restricted_full_resource_bound a b N L p q h B xs R:
 supplied p h B xs ->q<=p ->R<=tower(cubic_height a b N)2 ->N<=L ->2^(L-1)<=q ->
 R<=budget a b B.
Proof.
 intros HS HQ HR HN HL;eapply full_resource_bound;[eapply restrict_supply;[exact HQ|exact HS]|exact HR|exact HN|exact HL].
Qed.
Theorem full_resource_sum_bound a b N L p h B xs R:
 supplied p h B xs ->R<=tower(cubic_height a b N)2 ->N<=L ->2^(L-1)<=p ->
 R<=B+finite_allowance a b.
Proof.
 intros HS HR HN HL;pose proof(full_resource_bound a b N L p h B xs R HS HR HN HL)as H.
 unfold budget in H;eapply Nat.le_trans;[exact H|apply Nat.max_lub;lia].
Qed.
End PositiveNormalizationTowerSupply.
Print Assumptions PositiveNormalizationTowerSupply.cap_iff.
Print Assumptions PositiveNormalizationTowerSupply.restrict_supply.
Print Assumptions PositiveNormalizationTowerSupply.exact_height_comparison.
Print Assumptions PositiveNormalizationTowerSupply.standard_supply.
Print Assumptions PositiveNormalizationTowerSupply.supplied_tower.
Print Assumptions PositiveNormalizationTowerSupply.restrict_resource.
Print Assumptions PositiveNormalizationTowerSupply.full_resource_bound.
Print Assumptions PositiveNormalizationTowerSupply.restricted_full_resource_bound.
Print Assumptions PositiveNormalizationTowerSupply.full_resource_sum_bound.
