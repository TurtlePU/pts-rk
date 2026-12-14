(** Explicit numerical tower composition for the actual checked source and
    native-witness envelopes. All data bounds remain explicit premises. These
    estimates assert neither arithmetic-domain closure nor internal admission. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import PositiveNormalizationPeakEnvelope
 PositiveNormalizationSourceOutputResources PositiveNormalizationNativeBudgetBounds
 PositiveNormalizationSubstitutionWitnessBounds PositiveNormalizationLiftWitnessBounds.

Module PositiveNormalizationTowerCompatibility.
Import PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope
 PositiveNormalizationSourceOutputResources.PositiveNormalizationSourceOutputResources
 PositiveNormalizationNativeBudgetBounds.PositiveNormalizationNativeBudgetBounds
 PositiveNormalizationSubstitutionWitnessBounds.PositiveNormalizationSubstitutionWitnessBounds
 PositiveNormalizationLiftWitnessBounds.PositiveNormalizationLiftWitnessBounds.

Local Opaque native_constant history_native_constant history_frame lift_checking_budget.

Lemma tower_input h x :x<=tower h x.
Proof. change(tower 0 x<=tower h x);apply tower_height_monotone;lia. Qed.
Lemma quadratic_tower x :32*(S x)^2<=tower 2(x+3).
Proof.
 assert(HS:S x<=2^x)by apply successor_power_two.
 assert(HP:(S x)^2<=(2^x)^2)by(now apply Nat.pow_le_mono_l).
 assert(H:32*(S x)^2<=2^(2*x+5)).
 { replace(2*x+5)with(x*2+5)by lia;rewrite Nat.pow_add_r,Nat.pow_mul_r.
   change(2^5)with 32;nia. }
 assert(HE:2*x+5<=2^(x+3)).
 { rewrite Nat.pow_add_r;change(2^3)with 8;lia. }
 eapply Nat.le_trans;[exact H|];cbn[tower];apply Nat.pow_le_mono_r;lia.
Qed.
Lemma linear_tower x :64*S x<=tower 1(x+6).
Proof.
 cbn[tower];rewrite Nat.pow_add_r;change(2^6)with 64.
 pose proof(successor_power_two x);nia.
Qed.
Lemma tower_fixed_extension h seed j a :
 tower j(tower h seed+a)<=tower(h+j)(seed+a).
Proof.
 replace(h+j)with(j+h)by lia;rewrite tower_composition.
 apply tower_monotone;apply tower_additive.
Qed.

Theorem source_output_tower h seed s C :
 s<=seed ->C<=tower h seed ->
 source_output_cap s C<=tower(h+5)(seed+3).
Proof.
 intros HS HC;set(T:=tower h seed).
 assert(HST:s<=T)by(unfold T;pose proof(tower_input h seed);lia).
 assert(HP:2*(2*s+C+2)^2+10<=32*(S T)^2)by(fold T in HC;cbn[Nat.pow];nia).
 pose proof(quadratic_tower T)as HQ.
 eapply Nat.le_trans;[apply source_output_cap_elementary|].
 change(tower 3(2*(2*s+C+2)^2+10)<=tower(h+5)(seed+3)).
 eapply Nat.le_trans with(m:=tower 5(T+3)).
 - change(tower 3(2*(2*s+C+2)^2+10)<=tower(3+2)(T+3)).
   rewrite tower_composition;apply tower_monotone;lia.
 - unfold T;apply tower_fixed_extension.
Qed.

Theorem certificate_bound_tower h seed H M :
 H<=tower h seed ->M<=tower h seed ->
 8^(3*((S H)*(S M)+M)+2)<=tower(h+3)(seed+3).
Proof.
 intros HH HM;set(T:=tower h seed);fold T in HH,HM.
 assert(HP:3*(3*((S H)*(S M)+M)+2)<=32*(S T)^2).
 { assert(HMUL:(S H)*(S M)<=(S T)*(S T))by(apply Nat.mul_le_mono;lia).
   cbn[Nat.pow];nia. }
 change((2^3)^(3*((S H)*(S M)+M)+2)<=tower(h+3)(seed+3)).
 rewrite <-Nat.pow_mul_r.
 eapply Nat.le_trans with(m:=tower 3(T+3)).
 - change(tower 1(3*(3*((S H)*(S M)+M)+2))<=tower(1+2)(T+3)).
   rewrite tower_composition;apply tower_monotone.
   eapply Nat.le_trans;[exact HP|apply quadratic_tower].
 - unfold T;apply tower_fixed_extension.
Qed.

Corollary source_output_profile_tower h seed s C H M :
 s<=seed ->H<=tower h seed ->M<=tower h seed ->
 C<=8^(3*((S H)*(S M)+M)+2) ->
 source_output_cap s C<=tower(h+8)(seed+6).
Proof.
 intros HS HH HM HC.
 assert(HC':C<=tower(h+3)(seed+3))by(eapply Nat.le_trans;[exact HC|now apply certificate_bound_tower]).
 pose proof(source_output_tower(h+3)(seed+3)s C ltac:(lia)HC')as HResult.
 replace(h+3+5)with(h+8)in HResult by lia.
 replace(seed+3+3)with(seed+6)in HResult by lia;exact HResult.
Qed.

Theorem history_witness_tower h seed k R :
 history_native_constant<=seed ->R<=tower h seed ->k<=R ->
 k*history_frame R<=tower(h+4)(seed+6).
Proof.
 intros HD HR HK;set(T:=tower h seed);fold T in HR.
 assert(HD':history_native_constant<=T)by(unfold T;pose proof(tower_input h seed);lia).
 assert(HL:history_native_constant+7*R+60<=64*S T)by lia.
 eapply Nat.le_trans;[apply history_witness_elementary;exact HK|].
 change(tower 3(history_native_constant+7*R+60)<=tower(h+4)(seed+6)).
 eapply Nat.le_trans with(m:=tower 4(T+6)).
 - change(tower 3(history_native_constant+7*R+60)<=tower(3+1)(T+6)).
   rewrite tower_composition;apply tower_monotone.
   eapply Nat.le_trans;[exact HL|apply linear_tower].
 - unfold T;apply tower_fixed_extension.
Qed.
Theorem lift_witness_tower h seed k s :
 native_constant<=seed ->s<=tower h seed ->k<=s ->
 lift_checking_budget k s<=tower(h+3)(seed+6).
Proof.
 intros HD HS HK;set(T:=tower h seed);fold T in HS.
 assert(HD':native_constant<=T)by(unfold T;pose proof(tower_input h seed);lia).
 assert(HL:native_constant+7*s+36<=64*S T)by lia.
 eapply Nat.le_trans;[apply lift_checking_budget_elementary;exact HK|].
 change(tower 2(native_constant+7*s+36)<=tower(h+3)(seed+6)).
 eapply Nat.le_trans with(m:=tower 3(T+6)).
 - change(tower 2(native_constant+7*s+36)<=tower(2+1)(T+6)).
   rewrite tower_composition;apply tower_monotone.
   eapply Nat.le_trans;[exact HL|apply linear_tower].
 - unfold T;apply tower_fixed_extension.
Qed.

Lemma tower_height_linear h x :1<=x ->x+h<=tower h x.
Proof.
 intro HX;induction h;[cbn[tower];lia|].
 cbn[tower];pose proof(successor_power_two(tower h x));lia.
Qed.
Theorem tower_seed_to_two h seed :tower h seed<=tower(h+seed)2.
Proof.
 rewrite tower_composition;apply tower_monotone.
 pose proof(tower_height_linear seed 2 ltac:(lia));lia.
Qed.

End PositiveNormalizationTowerCompatibility.
Print Assumptions PositiveNormalizationTowerCompatibility.source_output_tower.
Print Assumptions PositiveNormalizationTowerCompatibility.certificate_bound_tower.
Print Assumptions PositiveNormalizationTowerCompatibility.source_output_profile_tower.
Print Assumptions PositiveNormalizationTowerCompatibility.history_witness_tower.
Print Assumptions PositiveNormalizationTowerCompatibility.lift_witness_tower.
Print Assumptions PositiveNormalizationTowerCompatibility.tower_seed_to_two.
