(** Every intermediate of an actual successful readback has a bounded local
    Horn instance. The bound uses the input's independent reduction profile,
    literal rank, scope and supplied script size; it does not assume a bound
    on an expanded readback proof tree. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds Rank Literals.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes
  NativeProofCodes CertificateAdequacy CertificateMassEncoding
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationEvaluation PositiveNormalizationReadback
  PositiveNormalizationSyntaxBounds PositiveNormalizationReductionProfile
  NormalTypeSubstitutionReadback NormalizedHornRules NormalizedHornCoverage
  NormalizedHornUniverse FiniteHornExecution FiniteHornTables.

Module NormalizedReadbackHornBounds.
Import RankEstimate NativeProofCodes.NativeProofCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationEvaluation.PositiveNormalizationEvaluation
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  CertificateMassEncoding.CertificateMassEncoding
  NormalizedHornRules.NormalizedHornRules NormalizedHornCoverage.NormalizedHornCoverage
  NormalizedHornUniverse.NormalizedHornUniverse.
Import ListNotations.

Definition budget R K M:=128*(R+K+M+1)^2.
Definition bounded R K M i:=code_size (encode_instance i)<=budget R K M.

Lemma reduct_fields n (t u:Term nat n) H M R :
  Profile t H M -> maxRankLiteral t<=R -> reduces_to nat n t u ->
  nodes u<=M /\ maxRankLiteral u<=R.
Proof.
  intros HP HR HS;pose proof (literal_reduction t u HS) as HU.
  destruct (rtc_steps _ _ _ HS) as [k HK];pose proof (HP _ _ HK);split;lia.
Qed.
Lemma normal_fields n (t u:Term nat n) d H M R :
  Profile t H M -> maxRankLiteral t<=R -> readN t d=Some u ->
  nodes u<=M /\ maxRankLiteral u<=R.
Proof.
  intros HP HR E;apply (reduct_fields _ t u H M R HP HR).
  apply (NormalTypeSubstitutionReadback.readback_reduces _ _ _ d),E.
Qed.
Lemma atomic_fields n (t u:Term nat n) d H M R :
  Profile t H M -> maxRankLiteral t<=R -> readA t d=Some u ->
  nodes u<=M /\ maxRankLiteral u<=R.
Proof. apply (normal_fields _ _ _ (NAtomic d)). Qed.

Lemma lambda_profiles n (A:Term nat n) b H M :
  Profile (lam A b) H M -> Profile A H M /\ Profile b H M.
Proof.
  intro HP;split.
  - apply (profile_context _ _ (fun t=>lam t b) A H M);[intros;constructor;assumption|intro;cbn [nodes];lia|exact HP].
  - apply (profile_context _ _ (lam A) b H M);[intros;constructor;assumption|intro;cbn [nodes];lia|exact HP].
Qed.
Lemma product_profiles n (A:Term nat n) B H M :
  Profile (Π A B) H M -> Profile A H M /\ Profile B H M.
Proof.
  intro HP;split.
  - apply (profile_context _ _ (fun t=>Π t B) A H M);[intros;constructor;assumption|intro;cbn [nodes];lia|exact HP].
  - apply (profile_context _ _ (fun t=>Π A t) B H M);[intros;constructor;assumption|intro;cbn [nodes];lia|exact HP].
Qed.
Lemma application_profiles n (f u:Term nat n) H M :
  Profile (app f u) H M -> Profile f H M /\ Profile u H M.
Proof.
  intro HP;split.
  - apply (profile_context _ _ (fun t=>app t u) f H M);[intros;constructor;assumption|intro;cbn [nodes];lia|exact HP].
  - apply (profile_context _ _ (app f) u H M);[intros;constructor;assumption|intro;cbn [nodes];lia|exact HP].
Qed.
Lemma target_profile n (t u:Term nat n) w H M R :
  Profile t H M -> maxRankLiteral t<=R -> witness_target t w=Some u ->
  Profile u H M /\ maxRankLiteral u<=R.
Proof.
  intros HP HR E;pose proof (RkEval.head_step_sound _ _
    (witness_target_head_step _ _ _ _ E)) as HS.
  split.
  - eapply profile_mono with (H:=H-1);[lia|reflexivity|].
    apply (profile_reduct _ 1 t u H M HP);econstructor;[exact HS|constructor].
  - pose proof (literal_step t u HS);lia.
Qed.

Lemma term_size n (t:Term nat n) R K M :
  n<=K -> maxRankLiteral t<=R -> nodes t<=M ->
  code_size (encode_term t)<=3*(R+K+M+1)*M.
Proof.
  intros Hn HR HM;pose proof (term_code_cap n t R (K+M) HR ltac:(lia)).
  nia.
Qed.

Ltac local_code R K M :=
  unfold bounded;cbn [encode_instance ExplicitRuleCodes.encode_list code_size];
  repeat match goal with
  | |- context [code_size (encode_term ?t)] =>
    let z:=fresh "z" in let E:=fresh "Ecode" in let H:=fresh "Hcode" in
    remember (code_size (encode_term t)) as z eqn:E;
    assert (H:z<=3*(R+K+M+1)*M) by (subst z;apply term_size;lia)
  end;
  written_nat_bounds;unfold budget;cbn [Nat.pow];nia.

Theorem readback_bound :
  (forall d n (t v:Term nat n) H M R K,
    readN t d=Some v -> Profile t H M -> maxRankLiteral t<=R ->
    n+code_size (encodeN d)<=K -> derivable (bounded R K M) (ReadNormal t d v)) /\
  (forall d n (t v:Term nat n) H M R K,
    readA t d=Some v -> Profile t H M -> maxRankLiteral t<=R ->
    n+code_size (encodeA d)<=K -> derivable (bounded R K M) (ReadAtomic t d v)) /\
  (forall w:WCert,True).
Proof.
  apply certificates_induction.
  - intros a IH n t v H M R K E HP HR HK.
    destruct (normal_fields _ _ _ _ _ _ _ HP HR E) as [NV RV].
    pose proof (profile_nodes _ _ _ _ HP) as NT.
    cbn [encodeN code_size] in HK.
    apply (use_instance _ (NormalAtomic t a v));[local_code R K M|reflexivity|].
    constructor;[eapply IH;[exact E|exact HP|exact HR|lia]|constructor].
  - intros da IHA db IHB n t v H M R K E HP HR HK;destruct t;try discriminate.
    cbn [readN] in E;destruct (readN t1 da) as [A|] eqn:EA;[|discriminate].
    destruct (readN t2 db) as [b|] eqn:EB;[|discriminate];injection E as <-.
    destruct (lambda_profiles _ _ _ _ _ HP) as [PA PB].
    cbn [maxRankLiteral] in HR;cbn [encodeN code_size] in HK.
    pose proof (profile_nodes _ _ _ _ PA) as NA;pose proof (profile_nodes _ _ _ _ PB) as NB.
    destruct (normal_fields _ _ _ _ _ _ R PA ltac:(lia) EA) as [NA' RA'];
      destruct (normal_fields _ _ _ _ _ _ R PB ltac:(lia) EB) as [NB' RB'].
    apply (use_instance _ (NormalLambda t1 t2 A b da db));[local_code R K M|reflexivity|].
    constructor;[eapply IHA;[exact EA|exact PA|lia|lia]|].
    constructor;[eapply IHB;[exact EB|exact PB|lia|lia]|constructor].
  - intros w _ q IH n t v H M R K E HP HR HK;cbn [readN] in E.
    destruct (witness_target t w) as [u|] eqn:EU;[|discriminate].
    destruct (target_profile _ _ _ _ _ _ _ HP HR EU) as [PU RU].
    destruct (normal_fields _ _ _ _ _ _ _ PU RU E) as [NV RV].
    pose proof (profile_nodes _ _ _ _ HP) as NT;pose proof (profile_nodes _ _ _ _ PU) as NU.
    cbn [encodeN code_size] in HK.
    apply (use_instance _ (NormalExpand t w q u v));[local_code R K M| |].
    + cbn [valid];rewrite EU;apply term_eqb_correct;reflexivity.
    + constructor;[eapply IH;[exact E|exact PU|exact RU|lia]|constructor].
  - intros n t v H M R K E HP HR HK;destruct t;try discriminate;injection E as <-.
    cbn [maxRankLiteral] in HR;cbn [encodeA code_size] in HK.
    apply (use_instance _ (AtomicSort n n0));[local_code R K M|reflexivity|constructor].
  - intros n t v H M R K E HP HR HK;destruct t;try discriminate;injection E as <-.
    cbn [encodeA code_size] in HK.
    pose proof (index_scope _ f);pose proof (fin_number_indexSize _ f).
    apply (use_instance _ (AtomicVariable n f));[local_code R K M|reflexivity|constructor].
  - intros da IHA db IHB n t v H M R K E HP HR HK;destruct t;try discriminate.
    cbn [readA] in E;destruct (readN t1 da) as [A|] eqn:EA;[|discriminate].
    destruct (readN t2 db) as [B|] eqn:EB;[|discriminate];injection E as <-.
    destruct (product_profiles _ _ _ _ _ HP) as [PA PB].
    cbn [maxRankLiteral] in HR;cbn [encodeA code_size] in HK.
    pose proof (profile_nodes _ _ _ _ PA) as NA;pose proof (profile_nodes _ _ _ _ PB) as NB.
    destruct (normal_fields _ _ _ _ _ _ R PA ltac:(lia) EA) as [NA' RA'];
      destruct (normal_fields _ _ _ _ _ _ R PB ltac:(lia) EB) as [NB' RB'].
    apply (use_instance _ (AtomicProduct t1 t2 A B da db));[local_code R K M|reflexivity|].
    constructor;[eapply IHA;[exact EA|exact PA|lia|lia]|].
    constructor;[eapply IHB;[exact EB|exact PB|lia|lia]|constructor].
  - intros df IHF du IHU n t v H M R K E HP HR HK;destruct t;try discriminate.
    cbn [readA] in E;destruct (readA t1 df) as [f|] eqn:EF;[|discriminate].
    destruct (readN t2 du) as [u|] eqn:EU;[|discriminate];injection E as <-.
    destruct (application_profiles _ _ _ _ _ HP) as [PF PU].
    cbn [maxRankLiteral] in HR;cbn [encodeA code_size] in HK.
    pose proof (profile_nodes _ _ _ _ PF) as NF;pose proof (profile_nodes _ _ _ _ PU) as NU.
    destruct (atomic_fields _ _ _ _ _ _ R PF ltac:(lia) EF) as [NF' RF'];
      destruct (normal_fields _ _ _ _ _ _ R PU ltac:(lia) EU) as [NU' RU'].
    apply (use_instance _ (AtomicApplication t1 t2 f u df du));[local_code R K M|reflexivity|].
    constructor;[eapply IHF;[exact EF|exact PF|lia|lia]|].
    constructor;[eapply IHU;[exact EU|exact PU|lia|lia]|constructor].
  - intros;exact I.
  - intros;exact I.
Qed.

Corollary readback_table n (t v:Term nat n) d H M R :
  readN t d=Some v -> Profile t H M -> maxRankLiteral t<=R ->
  let F:=budget R (n+code_size (encodeN d)) M in
  FiniteHornTables.accepts (program (universe F))
    (FiniteHornTables.encode_table (fst (FiniteHornExecution.run (program (universe F)))))
    (label (ReadNormal t d v))=true.
Proof. intros E HP HR F;apply bounded_complete;apply (proj1 readback_bound _ _ _ _ H);auto. Qed.
End NormalizedReadbackHornBounds.
Print Assumptions NormalizedReadbackHornBounds.readback_bound.
Print Assumptions NormalizedReadbackHornBounds.readback_table.
