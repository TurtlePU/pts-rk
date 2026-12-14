(** All-stage successful call counts relative to the literal returned
    certificate. The independent output cap is a numerical parameter, not
    an admission condition; the final corollaries use the actual output size.
    No typing or accepted-checker premise is required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationStratified PositiveNormalizationSubstitutionBounds
  PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution PositiveNormalizationCertificateGrowth.
Import ListNotations.

Module PositiveNormalizationOutputCalls.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationCertificateGrowth.PositiveNormalizationCertificateGrowth.

Definition AppRunInflates (ap : AppRun) := forall n d f u du out,
  outcome(ap n d f u du)=Some out ->
  normal_size d+normal_size du+3<=normal_size out.
Definition AppCallsCap (ap : AppRun) C B := forall n d f u du out,
  outcome(ap n d f u du)=Some out -> normal_size out<=C ->
  main_calls(ap n d f u du)<=B.
Definition SubCallsCap (sb : SubRun) C B := forall m n d t u du out,
  outcome(sb m n d t u du)=Some out -> normal_size out<=C ->
  main_calls(sb m n d t u du)<=B.

Ltac finish_calls :=
  unfold main_calls,normal_size,atomic_size,step_size,atomic_result_size in *;
  cbn [normal_record atomic_record step_record app_record wrap execution
    history_calls child map fst encodeN encodeA encodeW code_size] in *; nia.

Theorem substitution_calls_cap stage ap C B :
  AppRunInflates ap -> AppCallsCap ap C B ->
  (forall d m n t u du out,
    outcome(@subN_run_with stage ap d m n t u du)=Some out -> normal_size out<=C ->
    main_calls(@subN_run_with stage ap d m n t u du)<=normal_size d*(1+B)) /\
  (forall d m n t u du out,
    outcome(@subA_run_with stage ap d m n t u du)=Some out -> atomic_result_size out<=C ->
    main_calls(@subA_run_with stage ap d m n t u du)<=atomic_size d*(1+B)) /\
  (forall d m n t u du out,
    outcome(@subW_run_with stage ap d m n t u du)=Some out -> step_size out<=C ->
    main_calls(@subW_run_with stage ap d m n t u du)<=step_size d*(1+B)).
Proof.
  intros HI HC; apply certificates_induction.
  - intros a IH m n t u du out HO HCap; cbn[subN_run_with]in HO|-*.
    cbn[normal_record wrap outcome]in HO.
    destruct(outcome(subA_run_with stage ap a t u du))as[[a'|q]|]eqn:E;
      try discriminate;inversion HO;subst out.
    + assert(H:atomic_result_size(inl a')<=C)by(change(atomic_size a'<=C);change(2+atomic_size a'<=C)in HCap;lia).
      pose proof(IH _ _ _ _ _ _ E H);finish_calls.
    + pose proof(IH _ _ _ _ _ _ E HCap);finish_calls.
  - intros da IHA db IHB m n t u du out HO HCap;
      destruct t;cbn[subN_run_with normal_record wrap outcome]in HO|-*;try discriminate.
    destruct(outcome(subN_run_with stage ap da t1 u du))as[a'|]eqn:EA;
      destruct(outcome(@subN_run_with stage ap db(S m)n t2 u du))as[b'|]eqn:EB;
      try discriminate;inversion HO;subst out.
    assert(HA:normal_size a'<=C)by(change(3+normal_size a'+normal_size b'<=C)in HCap;lia).
    assert(HB:normal_size b'<=C)by(change(3+normal_size a'+normal_size b'<=C)in HCap;lia).
    pose proof(IHA _ _ _ _ _ _ EA HA);pose proof(IHB _ _ _ _ _ _ EB HB);finish_calls.
  - intros w IHW q IHQ m n t u du out HO HCap;cbn[subN_run_with]in HO|-*.
    destruct(witness_target_costed t w)as[v c];destruct v as[v|];
      cbn[normal_record wrap outcome]in HO;try discriminate.
    destruct(outcome(subW_run_with stage ap w t u du))as[w'|]eqn:EW;
      destruct(outcome(subN_run_with stage ap q v u du))as[q'|]eqn:EQ;
      try discriminate;inversion HO;subst out.
    assert(HW:step_size w'<=C)by(change(3+step_size w'+normal_size q'<=C)in HCap;lia).
    assert(HQ:normal_size q'<=C)by(change(3+step_size w'+normal_size q'<=C)in HCap;lia).
    pose proof(IHW _ _ _ _ _ _ EW HW);pose proof(IHQ _ _ _ _ _ _ EQ HQ);finish_calls.
  - intros m n t u du out HO HCap;destruct t;
      cbn[subA_run_with atomic_record wrap outcome]in HO|-*;try discriminate;finish_calls.
  - intros m n t u du out HO HCap;destruct t;
      cbn[subA_run_with atomic_record wrap outcome]in HO|-*;try discriminate;finish_calls.
  - intros da IHA db IHB m n t u du out HO HCap;destruct t;
      cbn[subA_run_with atomic_record wrap outcome]in HO|-*;try discriminate.
    destruct(outcome(subN_run_with stage ap da t1 u du))as[a'|]eqn:EA;
      destruct(outcome(@subN_run_with stage ap db(S m)n t2 u du))as[b'|]eqn:EB;
      try discriminate;inversion HO;subst out.
    assert(HA:normal_size a'<=C)by(change(3+normal_size a'+normal_size b'<=C)in HCap;lia).
    assert(HB:normal_size b'<=C)by(change(3+normal_size a'+normal_size b'<=C)in HCap;lia).
    pose proof(IHA _ _ _ _ _ _ EA HA);pose proof(IHB _ _ _ _ _ _ EB HB);finish_calls.
  - intros df IHF dx IHX m n t u du out HO HCap;destruct t;
      cbn[subA_run_with]in HO|-*;try discriminate HO.
    destruct(outcome(subA_run_with stage ap df t1 u du))as[[a'|q]|]eqn:EF;
      destruct(outcome(subN_run_with stage ap dx t2 u du))as[x'|]eqn:EX;
      cbn[atomic_record wrap outcome]in HO;try discriminate.
    + inversion HO;subst out.
      assert(HF:atomic_result_size(inl a')<=C)by(change(atomic_size a'<=C);change(3+atomic_size a'+normal_size x'<=C)in HCap;lia).
      assert(HX:normal_size x'<=C)by(change(3+atomic_size a'+normal_size x'<=C)in HCap;lia).
      pose proof(IHF _ _ _ _ _ _ EF HF);pose proof(IHX _ _ _ _ _ _ EX HX);finish_calls.
    + destruct(subst_at_costed m n t1 u)as[f' cf];destruct(subst_at_costed m n t2 u)as[x cx].
      cbn[atomic_record wrap outcome]in HO.
      destruct(outcome(ap(m+n)q f' x x'))as[q'|]eqn:EQ;try discriminate;inversion HO;subst out.
      pose proof(HI _ _ _ _ _ _ EQ)as HGrow.
      assert(HF:atomic_result_size(inr q)<=C)by(change(normal_size q<=C);cbn[atomic_result_size]in HCap;lia).
      assert(HX:normal_size x'<=C)by(cbn[atomic_result_size]in HCap;lia).
      pose proof(IHF _ _ _ _ _ _ EF HF);pose proof(IHX _ _ _ _ _ _ EX HX).
      pose proof(HC _ _ _ _ _ _ EQ HCap);finish_calls.
  - intros da IHA dx IHX m n t u du out HO HCap;destruct t;
      cbn[subW_run_with]in HO|-*;try discriminate HO;destruct t1;try discriminate HO.
    cbn[step_record wrap outcome]in HO.
    destruct(outcome(subN_run_with stage ap da t1_1 u du))as[a'|]eqn:EA;
      destruct(outcome(subN_run_with stage ap dx t2 u du))as[x'|]eqn:EX;
      try discriminate;inversion HO;subst out.
    assert(HA:normal_size a'<=C)by(change(3+normal_size a'+normal_size x'<=C)in HCap;lia).
    assert(HX:normal_size x'<=C)by(change(3+normal_size a'+normal_size x'<=C)in HCap;lia).
    pose proof(IHA _ _ _ _ _ _ EA HA);pose proof(IHX _ _ _ _ _ _ EX HX);finish_calls.
  - intros w IH m n t u du out HO HCap;destruct t;
      cbn[subW_run_with step_record wrap outcome]in HO|-*;try discriminate.
    destruct(outcome(subW_run_with stage ap w t1 u du))as[w'|]eqn:E;
      try discriminate;inversion HO;subst out.
    assert(HW:step_size w'<=C)by(change(2+step_size w'<=C)in HCap;lia).
    pose proof(IH _ _ _ _ _ _ E HW);finish_calls.
Qed.

Theorem application_calls_cap stage sb C B : SubCallsCap sb C B ->
  forall df n f u du out,
  outcome(@app_run_with stage sb df n f u du)=Some out -> normal_size out<=C ->
  main_calls(@app_run_with stage sb df n f u du)<=normal_size df+B.
Proof.
  intros HS df;induction df as[a|da IHA db IHB|w q IH];intros n f u du out HO HCap;
    cbn[app_run_with]in HO|-*.
  - finish_calls.
  - destruct f;cbn[app_record wrap outcome]in HO|-*;try discriminate.
    destruct(outcome(sb 0 n db f2 u du))as[q|]eqn:E;try discriminate;inversion HO;subst out.
    assert(HQ:normal_size q<=C)by(change(6+normal_size da+normal_size du+normal_size q<=C)in HCap;lia).
    pose proof(HS _ _ _ _ _ _ _ E HQ);finish_calls.
  - destruct(witness_target_costed f w)as[g c];destruct g as[g|];
      cbn[app_record wrap outcome]in HO;try discriminate.
    destruct(outcome(app_run_with stage sb q g u du))as[q'|]eqn:E;
      try discriminate;inversion HO;subst out.
    assert(HQ:normal_size q'<=C)by(change(5+step_size w+normal_size q'<=C)in HCap;lia).
    pose proof(IH _ _ _ _ _ E HQ);finish_calls.
Qed.

Lemma positive_power C k : 1 <= (S C)^k.
Proof. pose proof(Nat.pow_nonzero (S C) k ltac:(lia));lia. Qed.
Lemma cap_power C k : 0<k -> C<=(S C)^k.
Proof. destruct k;[lia|];intro H;rewrite Nat.pow_succ_r';pose proof(positive_power C k);nia. Qed.
Lemma absorb_application C k : C+(S C)^k<=(S C)^(S k).
Proof. rewrite Nat.pow_succ_r';pose proof(positive_power C k);nia. Qed.
Lemma absorb_substitution C k : 0<k -> C*(1+(S C)^k)<=(S C)^(S k).
Proof. intro H;rewrite Nat.pow_succ_r';pose proof(cap_power C k H);nia. Qed.

Lemma apply_run_inflates stage : AppRunInflates(apply_run stage).
Proof.
  intros n d f u du out H;rewrite apply_run_erasure in H.
  exact(proj1(workers_inflation stage)_ _ _ _ _ _ H).
Qed.

Theorem workers_calls_cap stage C :
  AppCallsCap(apply_run stage)C((S C)^(2*stage+1)) /\
  SubCallsCap(substitute_run stage)C((S C)^(2*stage+2)).
Proof.
  induction stage as[|r[HA HS]].
  - assert(HReject:AppCallsCap reject_run C 0)by(intros n d f u du out H;discriminate H).
    assert(HInfl:AppRunInflates reject_run)by(intros n d f u du out H;discriminate H).
    split;[intros n d f u du out H;discriminate H|].
    intros m n d t u du out HO HCap.
    pose proof(proj1(substitution_calls_cap 0 reject_run C 0 HInfl HReject)d m n t u du out HO HCap)as H.
    assert(HSize:normal_size d<=C).
    { pose proof HO as HE;rewrite substitute_run_erasure in HE.
      pose proof(proj2(workers_inflation 0)_ _ _ _ _ _ _ HE);lia. }
    change(main_calls(substitute_run 0 m n d t u du)<=normal_size d*(1+0))in H.
    change(main_calls(substitute_run 0 m n d t u du)<=(S C)^2).
    pose proof(cap_power C 2 ltac:(lia));nia.
  - assert(HApp:AppCallsCap(apply_run(S r))C((S C)^(2*S r+1))).
    { intros n d f u du out HO HCap.
      pose proof(application_calls_cap(S r)(substitute_run r)C((S C)^(2*r+2))HS d n f u du out HO HCap)as H.
      change(main_calls(apply_run(S r)n d f u du)<=normal_size d+(S C)^(2*r+2))in H.
      pose proof(apply_run_inflates(S r)_ _ _ _ _ _ HO)as HSize.
      replace(2*S r+1)with(S(2*r+2))by lia.
      eapply Nat.le_trans;[|apply absorb_application];lia. }
    split;[exact HApp|].
    intros m n d t u du out HO HCap.
    pose proof(proj1(substitution_calls_cap(S r)(apply_run(S r))C((S C)^(2*S r+1))
      (apply_run_inflates(S r))HApp)d m n t u du out HO HCap)as H.
    change(main_calls(substitute_run(S r)m n d t u du)<=normal_size d*(1+(S C)^(2*S r+1)))in H.
    assert(HSize:normal_size d<=C).
    { pose proof HO as HE;rewrite substitute_run_erasure in HE.
      pose proof(proj2(workers_inflation(S r))_ _ _ _ _ _ _ HE);lia. }
    replace(2*S r+2)with(S(2*S r+1))by lia.
    eapply Nat.le_trans;[|apply absorb_substitution;lia].
    eapply Nat.le_trans;[exact H|apply Nat.mul_le_mono_r;exact HSize].
Qed.

Corollary application_output_calls stage n d f u du out :
  outcome(apply_run stage n d f u du)=Some out ->
  main_calls(apply_run stage n d f u du)<=(S(normal_size out))^(2*stage+1).
Proof. intro H;exact(proj1(workers_calls_cap stage(normal_size out))_ _ _ _ _ _ H (Nat.le_refl _)). Qed.
Corollary substitution_output_calls stage m n d t u du out :
  outcome(substitute_run stage m n d t u du)=Some out ->
  main_calls(substitute_run stage m n d t u du)<=(S(normal_size out))^(2*stage+2).
Proof. intro H;exact(proj2(workers_calls_cap stage(normal_size out))_ _ _ _ _ _ _ H (Nat.le_refl _)). Qed.

Corollary atomic_output_calls stage d m n t u du out :
  outcome(@subA_run_with stage(apply_run stage)d m n t u du)=Some out ->
  main_calls(@subA_run_with stage(apply_run stage)d m n t u du)<=
    (S(atomic_result_size out))^(2*stage+2).
Proof.
  intro HO;set(C:=atomic_result_size out).
  pose proof(proj1(proj2(substitution_calls_cap stage(apply_run stage)C((S C)^(2*stage+1))
    (apply_run_inflates stage)(proj1(workers_calls_cap stage C))))d m n t u du out HO (Nat.le_refl C))as H.
  assert(HSize:atomic_size d<=C).
  { pose proof HO as HE.
    rewrite(proj1(proj2(sub_runs_erasure stage(apply_run stage)(apply_at stage)(apply_run_erasure stage))))in HE.
    pose proof(proj1(proj2(substitution_all_inflation stage))d m n t u du out HE)as HG.
    destruct out;cbn[AtomicInflates]in HG;unfold C;cbn[atomic_result_size];lia. }
  fold C;replace(2*stage+2)with(S(2*stage+1))by lia.
  eapply Nat.le_trans;[|apply absorb_substitution;lia].
  eapply Nat.le_trans;[exact H|apply Nat.mul_le_mono_r;exact HSize].
Qed.

Corollary step_output_calls stage d m n t u du out :
  outcome(@subW_run_with stage(apply_run stage)d m n t u du)=Some out ->
  main_calls(@subW_run_with stage(apply_run stage)d m n t u du)<=
    (S(step_size out))^(2*stage+2).
Proof.
  intro HO;set(C:=step_size out).
  pose proof(proj2(proj2(substitution_calls_cap stage(apply_run stage)C((S C)^(2*stage+1))
    (apply_run_inflates stage)(proj1(workers_calls_cap stage C))))d m n t u du out HO (Nat.le_refl C))as H.
  assert(HSize:step_size d<=C).
  { pose proof HO as HE.
    rewrite(proj2(proj2(sub_runs_erasure stage(apply_run stage)(apply_at stage)(apply_run_erasure stage))))in HE.
    exact(proj2(proj2(substitution_all_inflation stage))d m n t u du out HE). }
  fold C;replace(2*stage+2)with(S(2*stage+1))by lia.
  eapply Nat.le_trans;[|apply absorb_substitution;lia].
  eapply Nat.le_trans;[exact H|apply Nat.mul_le_mono_r;exact HSize].
Qed.

End PositiveNormalizationOutputCalls.
Print Assumptions PositiveNormalizationOutputCalls.substitution_calls_cap.
Print Assumptions PositiveNormalizationOutputCalls.application_calls_cap.
Print Assumptions PositiveNormalizationOutputCalls.workers_calls_cap.
Print Assumptions PositiveNormalizationOutputCalls.application_output_calls.
Print Assumptions PositiveNormalizationOutputCalls.substitution_output_calls.
Print Assumptions PositiveNormalizationOutputCalls.atomic_output_calls.
Print Assumptions PositiveNormalizationOutputCalls.step_output_calls.
