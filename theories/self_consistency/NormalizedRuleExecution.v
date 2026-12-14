(** Measured local guards and original annotated operations for Horn rules.
    No accepted-candidate or successful-guard premise is used for the costs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime Greedy.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes
  NativeProofCodes CertificateMass ExplicitSourceSize CertificateLookupCost CertificateEndpointCost
  StructuralEqualityCosts PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds NormalizedHornRules NormalizedHornUniverse NormalizedHornProgramBounds.
Module NormalizedRuleExecution.
Import ListNotations NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  ContextLookupCodes.ContextLookupCodes ExplicitSourceSize.ExplicitSourceSize
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  NormalizedHornRules.NormalizedHornRules NormalizedHornUniverse.NormalizedHornUniverse.

Fixpoint normal_run {n} (t:Term nat n) : bool*nat:=match t with
  | 𝓤 _|var _=>(true,1)
  | Π A B|lam A B=>let a:=normal_run A in let b:=normal_run B in
      (fst a&&fst b,3+snd a+snd b)
  | app f u=>let a:=normal_run f in let b:=normal_run u in
      ((fst a&&fst b)&&negb (isLambda f),4+snd a+snd b)
  end.
Theorem normal_value n (t:Term nat n) : fst (normal_run t)=normalb t.
Proof. induction t;cbn [normal_run normalb fst];congruence. Qed.
Theorem normal_work n (t:Term nat n) : snd (normal_run t)<=4*nodes t.
Proof. induction t;cbn [normal_run nodes snd];lia. Qed.
Definition valid_run i : bool*nat:=match i with
  | HExtend _ A _=>let r:=normal_run A in (fst r,4+snd r)
  | HLambda _ _ _ _ B _ _ _=>let r:=normal_run B in (fst r,4+snd r)
  | HApplication _ _ _ _ _ C _ _ _ _ _=>let r:=normal_run C in (fst r,4+snd r)
  | NormalExpand t w q u v=>let r:=witness_target_costed t w in
      match fst r with
      | Some t'=>let e:=StructuralEqualityCosts.term_costed t' u in (fst e,4+snd r+snd e)
      | None=>(false,4+snd r) end
  | _=>(true,4) end.
Theorem valid_value i : fst (valid_run i)=valid i.
Proof.
  destruct i;cbn [valid_run valid fst];rewrite ?normal_value;try reflexivity.
  rewrite witness_target_costed_correct;destruct (witness_target t w);cbn [fst];
    [apply StructuralEqualityCosts.term_costed_correct|reflexivity].
Qed.
Lemma weak_depth w : witness_depth w<=code_size (encodeW w).
Proof. induction w;cbn [witness_depth encodeW code_size];lia. Qed.
Definition validation_budget F:=64*(NormalizedHornProgramBounds.magnitude F+1)^5.
Theorem valid_work i F : code_size (encode_instance i)<=F->snd (valid_run i)<=validation_budget F.
Proof.
  intro HF;set (U:=NormalizedHornProgramBounds.magnitude F).
  pose proof (proj1 (NormalizedHornProgramBounds.magnitude_inflates F)) as HU;fold U in HU.
  destruct i;cbn [encode_instance ExplicitRuleCodes.encode_list code_size] in HF;
    cbn [valid_run snd];try solve [unfold validation_budget;fold U;cbn [Nat.pow];nia].
  all: try solve [match goal with |- context [snd (normal_run ?t)]=>
      pose proof (normal_work _ t);pose proof (NormalizedHornProgramBounds.term_nodes _ t) end;
      unfold validation_budget;fold U;cbn [Nat.pow];nia].
  assert (HT:encodingSize t<=U) by (apply NormalizedHornProgramBounds.term_field;lia).
  assert (HW:witness_depth w<=U) by (pose proof (weak_depth w);lia).
  pose proof (target_charge_uniform w _ t U HW HT) as HC.
  destruct (fst (witness_target_costed t w)) as [z|] eqn:E;cbn [snd].
  - rewrite witness_target_costed_correct in E.
    pose proof (witness_target_encoding w _ t z E) as HZ.
    pose proof (StructuralEqualityCosts.term_costed_bound _ z _ u) as HE.
    assert (HP:encodingSize t^3<=U^3) by (apply Nat.pow_le_mono_l;lia).
    unfold validation_budget,primitive_envelope in *;fold U;cbn [Nat.pow] in *;nia.
  - unfold validation_budget,primitive_envelope in *;fold U;cbn [Nat.pow] in *;nia.
Qed.

Definition output_run i : fact*nat:=match i with
  | HVariable G j=>let a:=CertificateLookupCost.lookup_run G j in
      (typing G (var j) (fst a),16+snd a)
  | _=>(output i,16) end.
Theorem output_value i : fst (output_run i)=output i.
Proof. destruct i;try reflexivity;cbn [output_run output fst];rewrite CertificateLookupCost.lookup_value;reflexivity. Qed.
Theorem output_work i F : code_size (encode_instance i)<=F->snd (output_run i)<=32*(F+1)^4.
Proof.
  intro HF;destruct i;cbn [output_run snd];try solve [cbn [Nat.pow];nia].
  cbn [encode_instance ExplicitRuleCodes.encode_list code_size] in HF.
  pose proof (context_mass_encoded _ G) as HG.
  pose proof (CertificateLookupCost.lookup_work _ G F i ltac:(lia)) as HW.
  cbn [Nat.pow] in *;nia.
Qed.
Definition inputs_run i : list fact*nat:=match i with
  | HApplication G f u A B C du U a b dc=>let v:=substCosted B U in
      ([typing G f (Π A B);typing G u A;typing G U A;typing G A (𝓤 a);
        typing (G&A) B (𝓤 b);typing G C (𝓤 b);ReadNormal u du U;ReadNormal (fst v) dc C],32+snd v)
  | _=>(inputs i,32) end.
Theorem inputs_value i : fst (inputs_run i)=inputs i.
Proof. destruct i;try reflexivity;cbn [inputs_run inputs fst];rewrite substCosted_correct;reflexivity. Qed.
Theorem inputs_work i F : code_size (encode_instance i)<=F->snd (inputs_run i)<=64*(F+1)^4.
Proof.
  intro HF;destruct i;cbn [inputs_run snd];try solve [cbn [Nat.pow];nia].
  cbn [encode_instance ExplicitRuleCodes.encode_list code_size] in HF.
  pose proof (NormalizedHornProgramBounds.term_nodes _ B) as HB.
  pose proof (NormalizedHornProgramBounds.term_nodes _ U) as HU.
  pose proof (CertificateEndpointCost.subst_work_envelope _ B U F ltac:(lia) ltac:(lia)) as HW.
  cbn [Nat.pow] in *;nia.
Qed.
End NormalizedRuleExecution.
Print Assumptions NormalizedRuleExecution.valid_value.
Print Assumptions NormalizedRuleExecution.valid_work.
Print Assumptions NormalizedRuleExecution.output_value.
Print Assumptions NormalizedRuleExecution.output_work.
Print Assumptions NormalizedRuleExecution.inputs_value.
Print Assumptions NormalizedRuleExecution.inputs_work.
