(** Both outputs of a generated application, including the classifier of
    its body result, are priced against the incoming application's memory.
    The representative may contain shared or duplicated typing metadata. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Rank Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateMassEncoding ArithmeticTreeCodes
  ReadbackTreeCodeEnvelope ElementaryTowerEnvelopes PositiveNormalizationMemory PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds PositiveNormalizationReadback MemoryFieldCoverage MemoryCoreReduction
  MemoryLiteralBounds NormalFormAlgebra NormalTypeEnvironments NormalTypeSubstitutionReadback
  NormalizedLeanOperations NormalizedLeanEnvironments NormalizedLeanMemory NormalizedHereditarySubstitution
  NormalizedTypeJudgments NormalizedLiteralSupport NormalizedAssemblyBounds FusedHereditaryCoverage
  WorkerBodySharedMemory WorkerBodyMemoryBounds WorkerBodyResetBudget WorkerBodySourcePackets
  ProofBinaryCodec ExplicitCompressedCompiler ExplicitSourceCompression RankCompression ExplicitSourceSize SortRenaming
  NormalizedSourcePackets.
Module WorkerBodyTypedSiblings.
Import RankEstimate ElementaryTowerEnvelopes.ElementaryTowerEnvelopes
  PositiveNormalizationMemory.PositiveNormalizationMemory PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds PositiveNormalizationReadback.PositiveNormalizationReadback
  MemoryFieldCoverage.MemoryFieldCoverage MemoryCoreReduction.MemoryCoreReduction MemoryLiteralBounds.MemoryLiteralBounds
  NormalFormAlgebra.NormalFormAlgebra NormalTypeEnvironments.NormalTypeEnvironments NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedLeanOperations.NormalizedLeanOperations NormalizedLeanEnvironments.NormalizedLeanEnvironments
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedLiteralSupport.NormalizedLiteralSupport
  NormalizedAssemblyBounds.NormalizedAssemblyBounds FusedHereditaryCoverage.FusedHereditaryCoverage
  WorkerBodySharedMemory.WorkerBodySharedMemory WorkerBodyMemoryBounds.WorkerBodyMemoryBounds
  WorkerBodyResetBudget.WorkerBodyResetBudget.

Definition number {n} (t:Term nat n):=ArithmeticTreeCodes.ArithmeticTreeCodes.encode (encode_term t).
Definition measured {n} R K (t:Term nat n):=maxRankLiteral t<=R /\ n+nodes t<=K.

Lemma code R h n (t:Term nat n) : measured R (2*cap R h) t -> number t<cap R (h+28).
Proof.
  intros [L M];pose proof (CertificateMassEncoding.CertificateMassEncoding.term_code_cap _ t _ _ L M) as T.
  pose proof (cap_seed R h) as H.
  pose (x:=Input 0).
  pose (size:=Product (Product (Constant 3) (Sum (Product (Constant 3) x) (Constant 1))) (Product (Constant 2) x)).
  pose (e:=Power (Constant 2) (Product (Constant 6) (Power (Constant 4) size))).
  assert (T':StructuralCodes.code_size (encode_term t)<=3*(3*cap R h+1)*(2*cap R h)) by nia.
  eapply Nat.lt_le_trans;[exact (ReadbackTreeCodeEnvelope.ReadbackTreeCodeEnvelope.tree_bound _ _ T')|].
  exact (cap_expression e R h (fun _=>cap R h) (fun _=>Nat.le_refl _) ltac:(change (6<=R+128);lia)).
Qed.

Lemma shared_pair R K n (D:Ctx nat n) t T (P:typ D t T) :
  normalb t=true -> shared (canonical P) K -> literals (lean P)<=R -> n<=K ->
  measured R (2*K) t /\ measured R (2*K) T.
Proof.
  intros NF SH L S;pose proof (fields_bounded _ _ _ SH) as HM.
  rewrite canonical_fields in HM by exact NF.
  pose proof (root_field _ _ _ _ P);pose proof (type_field _ _ _ _ P).
  pose proof (subject_literals _ _ _ _ P);pose proof (type_literals _ _ _ _ P).
  unfold measured;lia.
Qed.

Section Generated.
Context {n} (D:Ctx nat n) (W:wf D) (Ann:Term nat n) body A B da a b
  (PAnn:typ D Ann (𝓤 a)) (er:readN Ann da=Some A) (PA:typ D A (𝓤 a))
  (PC:typ (D&A) B (𝓤 b)) (NB:normalb B=true) (PB:typ (D&A) body B) u (PU:typ D u A).
Let PF:=typ_lambda D Ann body A B da a b PAnn er PA PC NB PB.

Theorem generated q R h f x kf ku :
  resources R h (point D W (MApp f x)) ->
  covers (canonical PF) (memory_rounds kf f) -> covers (canonical PU) (memory_rounds ku x) ->
  normalb (lam Ann body)=true -> normalb u=true -> a<=q ->
  exists v V (P:typ D v V),apply_nf (S q) n (lam Ann body) u=Some v /\
    subst_nf q 0 n B u=Some V /\ shared (canonical P) (cap R h) /\
    measured R (2*cap R h) v /\ measured R (2*cap R h) V /\
    number v<cap R (h+28) /\ number V<cap R (h+28).
Proof.
  intros [M [_ [_ [RW L]]]] CF CU HN HU aq.
  pose proof (M _ (rtc_refl _ _)) as origin.
  assert (shared_app:shared (MApp f x) (cap R h)).
  { apply initial;intros m path;specialize (M _ path);lia. }
  pose proof (source_grades D W Ann body A B da a b PAnn er PA PC NB PB u PU f x kf ku R CF CU HN HU RW L)
    as [_ [_ lower_literals]].
  apply andb_true_iff in HN as [_ Hbody].
  pose (ES:=single_environment q _ D A u a PA (type_normal _ _ _ _ PU) PU HU aq).
  pose (mu:=single_memory (canonical PU)).
  pose (HE:=single_erasure _ D u A PU HU).
  pose (HG:=single_garbage q _ D u A PU HU).
  pose (HC:=single_coverage q _ D A u PU HU).
  destruct (fused q _ _ _ _ PB) as [typed covered].
  destruct (typed Hbody _ D _ W ES) as (v & V & Ev & EV & [P] & _).
  pose proof (replacement_normal _ _ _ _ _ _ Hbody (environment_normal _ _ _ _ ES) Ev) as HNv.
  pose proof (covered Hbody _ D _ mu W ES HE HG HC v V P Ev) as cover_result.
  pose proof (derived_normal _ _ _ _ _ _ _ PB mu Hbody W (environment_ext _ _ _ _ _ _ _ HE ES) HG)
    as body_normal.
  set (raw:=memory_subst (lean PB) (canonical PU)).
  change (memory_normal (memory_rounds (S q) raw)=true) in body_normal.
  change (covers (canonical P) (memory_rounds (S q) raw)) in cover_result.
  destruct (earlier_body_limit _ f x (canonical PAnn) (canonical PB) (MPi (canonical PA) (canonical PC))
    (canonical PU) (lean PB) kf ku (cap R h) shared_app CF CU (pass_reduces _ _))
    as (N & _ & _ & shared_N & converge).
  specialize (converge _ (memory_rounds_reduces n (S q) raw)).
  rewrite <-(normal_reduces_equal _ _ _ body_normal converge) in shared_N.
  assert (shared_result:shared (canonical P) (cap R h)) by (eapply covered_shared;eassumption).
  pose proof (source_literals _ _ _ _ P _ _ cover_result) as literal_result.
  unfold raw in literal_result.
  destruct (shared_pair R (cap R h) _ D v V P HNv shared_result ltac:(lia) ltac:(lia)) as [vM VM].
  exists v,V,P;split.
  - change (subst_nf q 0 n body u=Some v);rewrite subst_nf_replace;exact Ev.
  - split;[now rewrite subst_nf_replace|].
    split;[exact shared_result|];split;[exact vM|];split;[exact VM|];split;apply code;assumption.
Qed.
End Generated.

Definition result {n} (D:Ctx nat n) q R h Ann body B u :=
  exists v V (P:typ D v V),apply_nf (S q) n (lam Ann body) u=Some v /\
    subst_nf q 0 n B u=Some V /\ shared (canonical P) (cap R h) /\
    measured R (2*cap R h) v /\ measured R (2*cap R h) V /\
    number v<cap R (h+28) /\ number V<cap R (h+28).

Lemma generated_cert n (D:Ctx nat n) W Ann body A B (PF:typ D (lam Ann body) (Π A B))
  u (PU:typ D u A) a (PA:typ D A (𝓤 a)) q R h f x kf ku :
  resources R h (point D W (MApp f x)) ->
  covers (canonical PF) (memory_rounds kf f) -> covers (canonical PU) (memory_rounds ku x) ->
  normalb (lam Ann body)=true -> normalb u=true -> a<=q -> result D q R h Ann body B u.
Proof.
  intros H CF CU NF NU aq.
  dependent elimination PF as [typ_lambda D Ann body A B da a' b PAnn er Pt PC NB PB].
  pose proof (grade_unique _ _ _ _ _ PA Pt) as grade.
  exact (generated D W Ann body A B da a' b PAnn er Pt PC NB PB u PU q R h f x kf ku H CF CU NF NU ltac:(lia)).
Qed.

(** Both operand coverages and the lower rank of the generated domain are
    reconstructed from the actual input typings. The function was neutral
    in the normal source application and became a lambda after replacement. *)
Theorem from_operands k n (G:Ctx nat k) (D:Ctx nat n) (W:wf D) q sigma mu
  (E:Environment (S q) G D sigma) (HE:forall i,erase (mu i)=sigma i)
  (HG:forall i,GarbageSafe D (mu i) (S q)) (HC:CoveredImages (S q) G D sigma mu)
  f x A B a b (PF:typ G f (Π A B)) (PX:typ G x A) (PA:typ G A (𝓤 a)) (PB:typ (G&A) B (𝓤 b))
  Ann body R h :
  normalb (app f x)=true -> replace_nf (S q) f sigma=Some (lam Ann body) ->
  resources R h (point D W (MApp (memory_replace mu (lean PF)) (memory_replace mu (lean PX)))) ->
  exists A' B' U,replace_nf (S q) A sigma=Some A' /\ replace_nf (S q) B (transpose sigma)=Some B' /\
    replace_nf (S q) x sigma=Some U /\ result D q R h Ann body B' U.
Proof.
  intros N EF resources_in.
  change (normalb f && normalb x && negb (isLambda f)=true) in N.
  repeat rewrite andb_true_iff in N;destruct N as [[NF NX] not_lam];apply negb_true_iff in not_lam.
  destruct (fused (S q) _ _ _ _ PF) as [typed_f covered_f].
  destruct (fused (S q) _ _ _ _ PX) as [typed_x covered_x].
  destruct (typed_f NF _ D _ W E) as (F & T & EF' & ET & [Q] & heads).
  rewrite EF in EF';injection EF' as <-.
  change (match replace_nf (S q) A sigma,replace_nf (S q) B (transpose sigma) with
    Some v,Some w=>Some (Π v w)|_,_=>None end=Some T) in ET.
  destruct (replace_nf (S q) A sigma) as [A'|] eqn:EA;[|discriminate].
  destruct (replace_nf (S q) B (transpose sigma)) as [B'|] eqn:EB;[|discriminate].
  injection ET as <-.
  destruct (typed_x NX _ D _ W E) as (U & T & EU & ET & [QU] & _).
  rewrite EA in ET;injection ET as <-.
  pose proof (type_normal _ _ _ _ PX) as NA.
  destruct (sorted_subcall _ _ _ _ _ (proj1 (fused (S q) _ _ _ _ PA)) NA _ D sigma W E)
    as (A1 & EA1 & _ & [QA]);rewrite EA in EA1;injection EA1 as <-.
  pose proof (product_grade_bound _ _ _ _ _ _ _ (heads not_lam eq_refl) NA PA PB) as [inside _].
  exists A',B',U;split;[reflexivity|split;[reflexivity|split;[exact EU|]]].
  eapply (generated_cert _ D W Ann body A' B' Q U QU a QA _ R h);[exact resources_in| | | | |lia].
  - exact (covered_f NF _ D sigma mu W E HE HG HC _ _ Q EF).
  - exact (covered_x NX _ D sigma mu W E HE HG HC _ _ QU EU).
  - exact (replacement_normal _ _ _ _ _ _ NF (environment_normal _ _ _ _ E) EF).
  - exact (replacement_normal _ _ _ _ _ _ NX (environment_normal _ _ _ _ E) EU).
Qed.

Import WorkerBodySourcePackets.WorkerBodySourcePackets NormalizedSourcePackets.NormalizedSourcePackets
  ExplicitCompressedCompiler.ExplicitCompressedCompiler ExplicitSourceCompression.ExplicitSourceCompression
  ExplicitSourceSize.ExplicitSourceSize.

Definition applications R h r root :=
  forall k n (G:Ctx nat k) (D:Ctx nat n) (W:wf D) q sigma mu (E:Environment (S q) G D sigma)
    (HE:forall i,erase (mu i)=sigma i) (HG:forall i,GarbageSafe D (mu i) (S q))
    (HC:CoveredImages (S q) G D sigma mu) f x A B C dx X a b dc
    (PF:typ G f (Π A B)) (PX:typ G x A) (PUN:typ G X A) (PA:typ G A (𝓤 a))
    (PB:typ (G&A) B (𝓤 b)) (PC:typ G C (𝓤 b)) NC RX RC Ann body,
  let P:=typ_application G f x A B C dx X a b dc PF PX PUN PA PB PC NC RX RC in
  path r root (S q) (point D W (memory_replace mu (lean P))) ->
  normalb (app f x)=true -> replace_nf (S q) f sigma=Some (lam Ann body) ->
  exists A' B' U,replace_nf (S q) A sigma=Some A' /\ replace_nf (S q) B (transpose sigma)=Some B' /\
    replace_nf (S q) x sigma=Some U /\ result D q R (h+(r-S q)*cost R) Ann body B' U.

Theorem application_paths R h r root : resources R h root -> applications R h r root.
Proof.
  intros initial k n G D W q sigma mu E HE HG HC f x A B C dx X a b dc PF PX PUN PA PB PC NC RX RC Ann body P
    walk normal computed.
  eapply (from_operands k n G D W q sigma mu E HE HG HC f x A B a b PF PX PA PB Ann body);
    [exact normal|exact computed|].
  eapply uniform;[|exact initial].
  eapply follow;[eapply follow;[exact walk|]|];cbn [P lean memory_replace];apply field,keep_value.
Qed.

Theorem binary_generated p c check n G t T proof : ProofBinaryCodec.decode p=Some c ->
  let d:=accepted_derivation c check n G t T proof in let rho:=RankCompression.compress (typing_support d) in
  let L:=ProofBinaryCodec.bitlength p in
  exists D (H:ContextData (SortRenaming.relabel_context rho G) D)
    (Q:TypePacket D (SortRenaming.relabel rho t) (SortRenaming.relabel rho T)),
    forall side r,applications (grade L) (height L) r (entry H Q side).
Proof.
  intros dec d rho L;destruct (native_binary_paths p c check n G t T proof dec) as (D & H & Q & paths).
  exists D,H,Q;intros side r;apply application_paths.
  specialize (paths side r r _ (start r (entry H Q side))).
  rewrite Nat.sub_diag,Nat.mul_0_l,Nat.add_0_r in paths;exact paths.
Qed.

End WorkerBodyTypedSiblings.
Print Assumptions WorkerBodyTypedSiblings.generated.
Print Assumptions WorkerBodyTypedSiblings.from_operands.
Print Assumptions WorkerBodyTypedSiblings.binary_generated.
