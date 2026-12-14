(** Numerical classification of the sizes of actual native witness terms.
    The fixed seed is the explicit sum of their closed constructor constants.
    Polynomial witness budgets are absorbed by a fixed number of the already
    checked primitive-envelope iterations. No runtime or admission claim. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationSyntaxBounds
 PositiveNormalizationPeakEnvelope PositiveNormalizationCheckingBounds
 PositiveNormalizationNativeDataBounds PositiveNormalizationNativeOperationBounds
 PositiveNormalizationLiftWitnessBounds PositiveNormalizationSubstitutionWitnessBounds.

Module PositiveNormalizationNativeBudgetBounds.
Import PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationPeakEnvelope.PositiveNormalizationPeakEnvelope
 PositiveNormalizationCheckingBounds.PositiveNormalizationCheckingBounds
 PositiveNormalizationNativeDataBounds.PositiveNormalizationNativeDataBounds
 PositiveNormalizationNativeOperationBounds.PositiveNormalizationNativeOperationBounds
 PositiveNormalizationLiftWitnessBounds.PositiveNormalizationLiftWitnessBounds
 PositiveNormalizationSubstitutionWitnessBounds.PositiveNormalizationSubstitutionWitnessBounds.

Definition native_constant := 1+quote_constant+generation_constant+binary_constant+
 terms_weight index_heads+terms_weight lift_heads+terms_weight substitution_heads+
 lift_constructor_weight+point_weight.

Local Opaque quote_constant generation_constant binary_constant index_heads
 lift_heads substitution_heads lift_constructor_weight point_weight.

Lemma native_constant_positive : 1<=native_constant.
Proof. unfold native_constant;lia. Qed.
Lemma native_constants x : native_constant<=x ->
 1<=x /\ quote_constant<=x /\ generation_constant<=x /\ binary_constant<=x /\
 terms_weight index_heads<=x /\ terms_weight lift_heads<=x /\
 terms_weight substitution_heads<=x /\ lift_constructor_weight<=x /\ point_weight<=x.
Proof. unfold native_constant;intros;repeat split;lia. Qed.

Lemma primitive_polynomial x : 16+20*x+12*x*x<=primitive_envelope x.
Proof. unfold primitive_envelope;cbn[Nat.pow];nia. Qed.
Lemma primitive_cube x : 9*x*x*x<=primitive_envelope x.
Proof. unfold primitive_envelope;cbn[Nat.pow];nia. Qed.
Lemma primitive_lower x : 16<=primitive_envelope x.
Proof. unfold primitive_envelope;cbn[Nat.pow];nia. Qed.
Lemma primitive_scale x : 16<=x -> 1000*x<=primitive_envelope x.
Proof. intro H;unfold primitive_envelope;cbn[Nat.pow];nia. Qed.

Lemma cap_primitive k x : 1<=k -> primitive_envelope x<=peak_cap k x.
Proof. intro H;change(peak_cap 1 x<=peak_cap k x);now apply peak_cap_depth_mono. Qed.
Lemma cap_constant k x : native_constant<=x -> native_constant<=peak_cap k x.
Proof. intro H;pose proof(peak_cap_input k x);lia. Qed.
Lemma cap_scale k x : 1<=k ->1000*peak_cap k x<=peak_cap(S k)x.
Proof.
 intro H;rewrite peak_cap_succ;apply primitive_scale.
 pose proof(primitive_lower x);pose proof(cap_primitive k x H);lia.
Qed.

Theorem binary_budget_iteration x u : native_constant<=x -> u<=x ->
 binary_budget u<=peak_cap 1 x.
Proof.
 intros HD HU;pose proof(native_constants x HD)as HH;decompose[and]HH.
 assert(HP:(S u)^4<=(S x)^4)by(apply Nat.pow_le_mono_l;lia).
 change(binary_budget u<=primitive_envelope x);unfold binary_budget.
 eapply Nat.le_trans with(m:=8*x*(S x)^4);[nia|].
 unfold primitive_envelope;change(8*x*(S x)^4<=16*((S x)*(S x)^4));nia.
Qed.
Theorem field_cap_iteration x u : native_constant<=x -> u<=x ->
 field_cap u<=peak_cap 1 x.
Proof.
 intros HD HU;pose proof(native_constants x HD)as HH;decompose[and]HH.
 pose proof(primitive_polynomial x);unfold field_cap;change(6*quote_constant*S u<=primitive_envelope x);nia.
Qed.
Theorem index_frame_iteration x u : native_constant<=x ->u<=x ->
 index_frame u<=peak_cap 3 x.
Proof.
 intros HD HU;pose proof(native_constants x HD)as HH;decompose[and]HH.
 pose proof(primitive_envelope_inflation x)as HInfl.
 pose proof(binary_budget_iteration(primitive_envelope x)(S u)
   ltac:(lia)ltac:(lia))as HB.
 change(binary_budget(S u)<=peak_cap 2 x)in HB.
 pose proof(primitive_polynomial x);pose proof(cap_primitive 2 x ltac:(lia)).
 pose proof(primitive_polynomial(peak_cap 2 x)).
 unfold index_frame;rewrite peak_cap_succ;nia.
Qed.
Theorem index_budget_iteration x u : native_constant<=x ->u<=x ->
 S u*index_frame u<=peak_cap 4 x.
Proof.
 intros HD HU;pose proof(index_frame_iteration x u HD HU).
 pose proof(primitive_envelope_inflation x);pose proof(cap_primitive 3 x ltac:(lia)).
 pose proof(primitive_polynomial(peak_cap 3 x));rewrite peak_cap_succ;nia.
Qed.

Theorem lift_frame_iteration x u : native_constant<=x ->u<=x ->
 lift_frame u<=peak_cap 5 x.
Proof.
 intros HD HU;pose proof(native_constants x HD)as HH;decompose[and]HH.
 pose proof(primitive_envelope_inflation x)as HInfl.
 pose proof(field_cap_iteration x u HD HU)as HF.
 pose proof(binary_budget_iteration(primitive_envelope x)(S u)ltac:(lia)ltac:(lia))as HB.
 change(binary_budget(S u)<=peak_cap 2 x)in HB.
 pose proof(index_frame_iteration(primitive_envelope x)(S u)ltac:(lia)ltac:(lia))as HI.
 rewrite peak_cap_shift in HI.
 pose proof(cap_primitive 4 x ltac:(lia)).
 pose proof(peak_cap_depth_mono 2 4 x ltac:(lia)).
 pose proof(primitive_polynomial(peak_cap 4 x)).
 unfold lift_frame;change(field_cap u<=primitive_envelope x)in HF.
 rewrite peak_cap_succ;nia.
Qed.
Theorem lift_budget_iteration x u : native_constant<=x ->u<=x ->
 lift_budget u<=peak_cap 7 x.
Proof.
 intros HD HU;pose proof(primitive_polynomial x).
 pose proof(lift_frame_iteration(primitive_envelope x)(2*u)ltac:(lia)ltac:(lia))as HL.
 rewrite peak_cap_shift in HL.
 pose proof(peak_cap_input 6 x);pose proof(primitive_polynomial(peak_cap 6 x)).
 unfold lift_budget;rewrite peak_cap_succ;nia.
Qed.

Lemma primitive_substitution_sum a b c d e f g h y :
 a<=y ->b<=y ->c<=y ->d<=y ->e<=y ->f<=y ->g<=y ->h<=y ->
 16+a+8*b+c+d+e*f+g*h<=primitive_envelope y.
Proof.
 intros;pose proof(primitive_polynomial y).
 assert(e*f<=y*y)by(apply Nat.mul_le_mono;assumption).
 assert(g*h<=y*y)by(apply Nat.mul_le_mono;assumption).
 lia.
Qed.

Theorem substitution_frame_iteration x u : native_constant<=x ->u<=x ->
 substitution_frame u<=peak_cap 6 x.
Proof.
 intros HD HU;pose proof(native_constants x HD)as HH;decompose[and]HH.
 pose proof(primitive_envelope_inflation x)as HInfl.
 pose proof(primitive_polynomial x)as HP;pose proof(primitive_cube x)as HCube.
 assert(HF:substitution_field_cap u<=primitive_envelope x).
 { unfold substitution_field_cap.
   eapply Nat.le_trans with(m:=6*x*(S x)^2).
   - apply Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_l;lia].
   - unfold primitive_envelope;cbn[Nat.pow];nia. }
 assert(HG:generation_constant*(3*u)^2<=primitive_envelope x).
 { eapply Nat.le_trans with(m:=x*(3*x)^2).
   - apply Nat.mul_le_mono;[lia|apply Nat.pow_le_mono_l;lia].
   - cbn[Nat.pow];nia. }
 pose proof(binary_budget_iteration(primitive_envelope x)(S u)ltac:(lia)ltac:(lia))as HB.
 change(binary_budget(S u)<=peak_cap 2 x)in HB.
 pose proof(index_frame_iteration(primitive_envelope x)(S u)ltac:(lia)ltac:(lia))as HI.
 rewrite peak_cap_shift in HI.
 pose proof(lift_frame_iteration x u HD HU)as HL.
 pose proof(cap_primitive 5 x ltac:(lia)).
 pose proof(peak_cap_depth_mono 2 5 x ltac:(lia));pose proof(peak_cap_depth_mono 4 5 x ltac:(lia)).
 pose proof(primitive_polynomial(peak_cap 5 x)).
 unfold substitution_frame;rewrite peak_cap_succ.
 apply primitive_substitution_sum;lia.
Qed.
Theorem substitution_budget_iteration x u : native_constant<=x ->u<=x ->
 substitution_budget u<=peak_cap 8 x.
Proof.
 intros HD HU;pose proof(primitive_polynomial x).
 assert(HA:2*(S u)^2<=primitive_envelope x)by(cbn[Nat.pow];nia).
 pose proof(substitution_frame_iteration(primitive_envelope x)(2*(S u)^2)ltac:(lia)HA)as HL.
 rewrite peak_cap_shift in HL.
 pose proof(peak_cap_input 7 x);pose proof(primitive_polynomial(peak_cap 7 x)).
 unfold substitution_budget;rewrite peak_cap_succ;nia.
Qed.

Theorem lift_checking_frame_iteration x u : native_constant<=x ->u<=x ->
 lift_checking_frame u<=peak_cap 9 x.
Proof.
 intros HD HU;pose proof(native_constants x HD)as HH;decompose[and]HH.
 pose proof(field_cap_iteration x u HD HU);pose proof(binary_budget_iteration x u HD HU).
 pose proof(index_budget_iteration x u HD HU);pose proof(lift_budget_iteration x u HD HU).
 pose proof(substitution_budget_iteration x u HD HU).
 pose proof(peak_cap_input 8 x);pose proof(peak_cap_depth_mono 1 8 x ltac:(lia)).
 pose proof(peak_cap_depth_mono 4 8 x ltac:(lia));pose proof(peak_cap_depth_mono 7 8 x ltac:(lia)).
 pose proof(cap_scale 8 x ltac:(lia));unfold lift_checking_frame;nia.
Qed.

Theorem lift_checking_budget_iteration k s x :
 native_constant<=x ->s<=x ->k<=x ->
 lift_checking_budget k s<=peak_cap(2*k+11)x.
Proof.
 intros HD HS HK.
 assert(HC:checking_cap k s<=peak_cap(S(2*k))x)by(apply peak_cap_input_mono;exact HS).
 pose proof(lift_checking_frame_iteration(peak_cap(S(2*k))x)(checking_cap k s)
   (cap_constant _ _ HD)HC)as HF.
 rewrite peak_cap_compose in HF.
 replace(9+S(2*k))with(2*k+10)in HF by lia.
 pose proof(peak_cap_input(2*k+10)x).
 pose proof(primitive_polynomial(peak_cap(2*k+10)x)).
 unfold lift_checking_budget;replace(2*k+11)with(S(2*k+10))by lia.
 rewrite peak_cap_succ;nia.
Qed.

Corollary lift_checking_budget_elementary k s : k<=s ->
 lift_checking_budget k s<=2^(2^(native_constant+7*s+36)).
Proof.
 intro HK;eapply Nat.le_trans with(m:=peak_cap(2*k+11)(native_constant+s)).
 - apply lift_checking_budget_iteration;lia.
 - eapply Nat.le_trans;[apply peak_cap_elementary|].
   apply Nat.pow_le_mono_r;[lia|];apply Nat.pow_le_mono_r;lia.
Qed.

Definition history_native_constant := native_constant+1+
 encodingSize replacement_endpoint+history_constructor_weight.

Local Opaque replacement_endpoint history_constructor_weight.

Lemma history_native_constants x : history_native_constant<=x ->
 native_constant<=x /\ 1<=x /\ encodingSize replacement_endpoint<=x /\
 history_constructor_weight<=x.
Proof. unfold history_native_constant;intros;repeat split;lia. Qed.

Theorem replacement_budget_iteration R x : history_native_constant<=x ->2^R<=x ->
 replacement_budget R<=peak_cap(2*R+16)x.
Proof.
 intros HD HR;destruct(history_native_constants x HD)as[HN[HX[HE HH]]].
 assert(HR':R<=x)by(pose proof(successor_power_two R);lia).
 assert(HC:native_cap R<=peak_cap 4 x)by(apply peak_cap_input_mono;exact HR).
 pose proof(field_cap_iteration(peak_cap 4 x)(native_cap R)(cap_constant _ _ HN)HC)as HF.
 rewrite peak_cap_compose in HF;cbn[Nat.add]in HF.
 pose proof(lift_checking_budget_iteration R(native_cap R)(peak_cap 4 x)
   (cap_constant _ _ HN)HC ltac:(pose proof(peak_cap_input 4 x);lia))as HL.
 rewrite peak_cap_compose in HL.
 replace(2*R+11+4)with(2*R+15)in HL by lia.
 pose proof(native_constants x HN)as HHN;decompose[and]HHN.
 pose proof(peak_cap_depth_mono 5(2*R+15)x ltac:(lia)).
 pose proof(peak_cap_input(2*R+15)x).
 pose proof(cap_scale(2*R+15)x ltac:(lia)).
 unfold replacement_budget;replace(2*R+16)with(S(2*R+15))by lia.
 lia.
Qed.

Theorem history_frame_iteration R x : history_native_constant<=x ->2^R<=x ->
 history_frame R<=peak_cap(2*R+17)x.
Proof.
 intros HD HR;destruct(history_native_constants x HD)as[HN[HX[HE HH]]].
 assert(HC:native_cap R<=peak_cap 4 x)by(apply peak_cap_input_mono;exact HR).
 pose proof(native_constants x HN)as HHN;decompose[and]HHN.
 pose proof(field_cap_iteration(peak_cap 4 x)(native_cap R)(cap_constant _ _ HN)HC)as HF.
 pose proof(binary_budget_iteration(peak_cap 4 x)(native_cap R)(cap_constant _ _ HN)HC)as HB.
 pose proof(index_budget_iteration(peak_cap 4 x)(native_cap R)(cap_constant _ _ HN)HC)as HI.
 pose proof(substitution_budget_iteration(peak_cap 4 x)(native_cap R)(cap_constant _ _ HN)HC)as HS.
 rewrite peak_cap_compose in HF,HB,HI,HS;cbn[Nat.add]in HF,HB,HI,HS.
 assert(HG:generation_constant*(3*native_cap R)^2<=peak_cap 5 x).
 { rewrite peak_cap_succ.
   eapply Nat.le_trans with(m:=peak_cap 4 x*(3*peak_cap 4 x)^2).
   - apply Nat.mul_le_mono;[pose proof(peak_cap_input 4 x);lia|apply Nat.pow_le_mono_l;lia].
   - replace(peak_cap 4 x*(3*peak_cap 4 x)^2)with(9*peak_cap 4 x*peak_cap 4 x*peak_cap 4 x)
      by(cbn[Nat.pow];nia);apply primitive_cube. }
 pose proof(replacement_budget_iteration R x HD HR)as HP.
 pose proof(peak_cap_depth_mono 5(2*R+16)x ltac:(lia)).
 pose proof(peak_cap_depth_mono 8(2*R+16)x ltac:(lia)).
 pose proof(peak_cap_depth_mono 12(2*R+16)x ltac:(lia)).
 pose proof(peak_cap_input(2*R+16)x).
 pose proof(cap_scale(2*R+16)x ltac:(lia)).
 unfold history_frame;replace(2*R+17)with(S(2*R+16))by lia;nia.
Qed.

Theorem history_witness_iteration k R x :
 history_native_constant<=x ->2^R<=x ->k<=R ->
 k*history_frame R<=peak_cap(2*R+18)x.
Proof.
 intros HD HR HK;pose proof(history_frame_iteration R x HD HR).
 pose proof(successor_power_two R);pose proof(peak_cap_input(2*R+17)x).
 pose proof(primitive_polynomial(peak_cap(2*R+17)x)).
 replace(2*R+18)with(S(2*R+17))by lia;rewrite peak_cap_succ;nia.
Qed.

Corollary history_witness_elementary k R : k<=R ->
 k*history_frame R<=2^(2^(2^(history_native_constant+7*R+60))).
Proof.
 intro HK;eapply Nat.le_trans with(m:=peak_cap(2*R+18)(history_native_constant+2^R)).
 - apply history_witness_iteration;lia.
 - eapply Nat.le_trans;[apply peak_cap_elementary|].
   apply Nat.pow_le_mono_r;[lia|];apply Nat.pow_le_mono_r;[lia|].
   assert(HP:2^R<=2^(history_native_constant+7*R+59))by(apply Nat.pow_le_mono_r;lia).
   pose proof(successor_power_two(history_native_constant+7*R+59)).
   replace(history_native_constant+7*R+60)with(S(history_native_constant+7*R+59))by lia.
   rewrite Nat.pow_succ_r';lia.
Qed.

End PositiveNormalizationNativeBudgetBounds.
Print Assumptions PositiveNormalizationNativeBudgetBounds.binary_budget_iteration.
Print Assumptions PositiveNormalizationNativeBudgetBounds.lift_budget_iteration.
Print Assumptions PositiveNormalizationNativeBudgetBounds.substitution_budget_iteration.
Print Assumptions PositiveNormalizationNativeBudgetBounds.lift_checking_budget_iteration.
Print Assumptions PositiveNormalizationNativeBudgetBounds.lift_checking_budget_elementary.
Print Assumptions PositiveNormalizationNativeBudgetBounds.history_frame_iteration.
Print Assumptions PositiveNormalizationNativeBudgetBounds.history_witness_elementary.
