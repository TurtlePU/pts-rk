(** Every accepted positive certificate is bounded by an independent profile of
    ALL original annotated beta chains. This is not a supplied certificate-size
    premise: the proof follows the actual checker and its computed successors. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds PositiveNormalizationReductionProfile.

Module PositiveNormalizationCertificateHeight.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Lemma profile_pi_parts n(A:Term nat n)B H M :
 Profile(Π A B)H M ->Profile A H M /\ Profile B H M.
Proof.
 intro HP;split.
 - eapply profile_context with(f:=fun x=>Π x B);[intros;now constructor|intro;cbn[nodes];lia|exact HP].
 - eapply profile_context with(f:=fun x=>Π A x);[intros;now constructor|intro;cbn[nodes];lia|exact HP].
Qed.
Lemma profile_lam_parts n(A:Term nat n)b H M :
 Profile(lam A b)H M ->Profile A H M /\ Profile b H M.
Proof.
 intro HP;split.
 - eapply profile_context with(f:=fun x=>lam x b);[intros;now constructor|intro;cbn[nodes];lia|exact HP].
 - eapply profile_context with(f:=fun x=>lam A x);[intros;now constructor|intro;cbn[nodes];lia|exact HP].
Qed.
Lemma profile_app_parts n(f u:Term nat n)H M :
 Profile(app f u)H M ->Profile f H M /\ Profile u H M.
Proof.
 intro HP;split.
 - eapply profile_context with(f:=fun x=>app x u);[intros;now constructor|intro;cbn[nodes];lia|exact HP].
 - eapply profile_context with(f:=fun x=>app f x);[intros;now constructor|intro;cbn[nodes];lia|exact HP].
Qed.
Lemma witness_target_step w :forall n(t u:Term nat n),
 witness_target t w=Some u ->step nat n t u.
Proof.
 induction w as[da du|w IH];intros n t u HT;destruct t;try discriminate.
 - destruct t1;try discriminate;inversion HT;constructor.
 - cbn[witness_target]in HT;destruct(witness_target t1 w)as[v|]eqn:HV;try discriminate.
   inversion HT;subst;constructor;now apply IH.
Qed.

Definition potential phase H M v :=3*((S H)*(S M)+v)+phase.
Lemma potential_structural a b H M v w :a<=2 ->w<v ->
 potential a H M w<potential b H M v.
Proof. unfold potential;intros;nia. Qed.
Lemma potential_step a b H M v w :a<=2 ->w<=M ->
 potential a H M w<potential b(S H)M v.
Proof. unfold potential;intros;nia. Qed.
Lemma potential_phase a b H M v :a<b ->potential a H M v<potential b H M v.
Proof. unfold potential;intros;lia. Qed.
Lemma power_positive k :1<=8^k.
Proof. pose proof(Nat.pow_nonzero 8 k ltac:(lia));lia. Qed.
Lemma unary_power a p r :a<=8^p ->p<r ->2+a<=8^r.
Proof.
 intros HA HP;destruct r;[lia|].
 assert(H:a<=8^r)by(eapply Nat.le_trans;[exact HA|apply Nat.pow_le_mono_r;lia]).
 rewrite Nat.pow_succ_r';pose proof(power_positive r);nia.
Qed.
Lemma binary_power a b p q r :a<=8^p ->b<=8^q ->p<r ->q<r ->3+a+b<=8^r.
Proof.
 intros HA HB HP HQ;destruct r;[lia|].
 assert(H1:a<=8^r)by(eapply Nat.le_trans;[exact HA|apply Nat.pow_le_mono_r;lia]).
 assert(H2:b<=8^r)by(eapply Nat.le_trans;[exact HB|apply Nat.pow_le_mono_r;lia]).
 rewrite Nat.pow_succ_r';pose proof(power_positive r);nia.
Qed.

Ltac resize_certificate lhs :=
 lazymatch goal with|-_<= ?rhs=>change(lhs<=rhs)end.

Theorem accepted_certificate_profile_bound :
 (forall d n(t:Term nat n)H M,checkN t d=true ->Profile t H M ->
 normal_size d<=8^potential 2 H M(nodes t)) /\
 (forall d n(t:Term nat n)H M,checkA t d=true ->Profile t H M ->
 atomic_size d<=8^potential 1 H M(nodes t)) /\
 (forall d n(t:Term nat n)H M,checkW t d=true ->Profile t H M ->
 step_size d<=8^potential 0 H M(nodes t)).
Proof.
 apply certificates_induction.
 - intros a IH n t H M HC HP;cbn[checkN]in HC.
   resize_certificate (2+atomic_size a);eapply unary_power;[exact(IH _ _ _ _ HC HP)|apply potential_phase;lia].
 - intros da IHA db IHB n t H M HC HP;destruct t;try discriminate HC.
   apply andb_true_iff in HC as[HA HB].
   destruct(profile_lam_parts _ _ _ _ _ HP)as[HPA HPB].
   resize_certificate (3+normal_size da+normal_size db);eapply binary_power;
   [exact(IHA _ _ _ _ HA HPA)|exact(IHB _ _ _ _ HB HPB)|
    apply potential_structural;cbn[nodes];lia|apply potential_structural;cbn[nodes];lia].
 - intros w IHW q IHQ n t H M HC HP;cbn[checkN]in HC.
   destruct(witness_target t w)as[u|]eqn:HT;try discriminate HC.
   apply andb_true_iff in HC as[HW HQ].
   pose proof(witness_target_step w n t u HT)as HS.
   pose proof(profile_step_positive _ _ _ _ _ HP HS)as HH.
   destruct H as[|H];[lia|].
   pose proof(profile_step _ _ _ _ _ HP HS)as HU.
   pose proof(profile_nodes _ _ _ _ HU)as HM.
   resize_certificate (3+step_size w+normal_size q);eapply binary_power;
   [exact(IHW _ _ _ _ HW HP)|exact(IHQ _ _ _ _ HQ HU)|
    apply potential_phase;lia|apply potential_step;lia].
 - intros n t H M HC HP;resize_certificate (1);apply power_positive.
 - intros n t H M HC HP;resize_certificate (1);apply power_positive.
 - intros da IHA db IHB n t H M HC HP;destruct t;try discriminate HC.
   apply andb_true_iff in HC as[HA HB].
   destruct(profile_pi_parts _ _ _ _ _ HP)as[HPA HPB].
   resize_certificate (3+normal_size da+normal_size db);eapply binary_power;
   [exact(IHA _ _ _ _ HA HPA)|exact(IHB _ _ _ _ HB HPB)|
    apply potential_structural;cbn[nodes];lia|apply potential_structural;cbn[nodes];lia].
 - intros df IHF du IHU n t H M HC HP;destruct t;try discriminate HC.
   apply andb_true_iff in HC as[HF HU].
   destruct(profile_app_parts _ _ _ _ _ HP)as[HPF HPU].
   resize_certificate (3+atomic_size df+normal_size du);eapply binary_power;
   [exact(IHF _ _ _ _ HF HPF)|exact(IHU _ _ _ _ HU HPU)|
    apply potential_structural;cbn[nodes];lia|apply potential_structural;cbn[nodes];lia].
 - intros da IHA du IHU n t H M HC HP;destruct t;try discriminate HC;
   destruct t1;try discriminate HC.
   apply andb_true_iff in HC as[HA HU].
   destruct(profile_app_parts _ _ _ _ _ HP)as[HPL HPU].
   destruct(profile_lam_parts _ _ _ _ _ HPL)as[HPA HPB].
   resize_certificate (3+normal_size da+normal_size du);eapply binary_power;
   [exact(IHA _ _ _ _ HA HPA)|exact(IHU _ _ _ _ HU HPU)|
    apply potential_structural;cbn[nodes];lia|apply potential_structural;cbn[nodes];lia].
 - intros w IH n t H M HC HP;destruct t;try discriminate HC.
   destruct(profile_app_parts _ _ _ _ _ HP)as[HPF HPU].
   resize_certificate (2+step_size w);eapply unary_power;[exact(IH _ _ _ _ HC HPF)|].
   apply potential_structural;cbn[nodes];lia.
Qed.

Corollary accepted_normal_profile_bound n(t:Term nat n)d H M :
 checkN t d=true ->Profile t H M ->normal_size d<=8^(3*((S H)*(S M)+M)+2).
Proof.
 intros HC HP;pose proof(proj1 accepted_certificate_profile_bound d n t H M HC HP)as HB.
 pose proof(profile_nodes _ _ _ _ HP).
 eapply Nat.le_trans;[exact HB|apply Nat.pow_le_mono_r;unfold potential;lia].
Qed.

End PositiveNormalizationCertificateHeight.
Print Assumptions PositiveNormalizationCertificateHeight.witness_target_step.
Print Assumptions PositiveNormalizationCertificateHeight.accepted_certificate_profile_bound.
Print Assumptions PositiveNormalizationCertificateHeight.accepted_normal_profile_bound.
