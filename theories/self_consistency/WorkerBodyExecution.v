(** The uniform reset bound specialized to the actual results of the two
    structural worker calls and to a closed, accepted binary input. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Runtime.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryTyping PositiveNormalizationMemoryConfluence PositiveNormalizationMemoryReduction MemoryLiteralBounds
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedLeanMemory NormalizedLeanOperations
  NormalizedLeanEnvironments NormalizedGradeSupport NormalizedScopeFields NormalizedAssemblyBounds
  NormalizedHereditarySubstitution NormalTypeEnvironments NormalFormAlgebra NormalTypeSubstitutionReadback
  StructuralCodes ProofBinaryCodec ExplicitProofChecker ExplicitRuleCodes ExplicitTranslationExecution
  CompletedMemoryInitialization BinaryPartialWorkerCodes FusedHereditaryCoverage WorkerBodyResetBudget.

Module WorkerBodyExecution.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction MemoryLiteralBounds.MemoryLiteralBounds
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanOperations.NormalizedLeanOperations
  NormalizedLeanEnvironments.NormalizedLeanEnvironments NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedScopeFields.NormalizedScopeFields NormalizedAssemblyBounds.NormalizedAssemblyBounds
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution NormalTypeEnvironments.NormalTypeEnvironments
  NormalFormAlgebra.NormalFormAlgebra NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  FusedHereditaryCoverage.FusedHereditaryCoverage WorkerBodyResetBudget.WorkerBodyResetBudget.

Section Incoming.
Context {k n} (G:Ctx nat k) (D:Ctx nat n) (W:wf D) r (sigma:Fin k->Term nat n) (mu:Fin k->memory n)
  (E:Environment r G D sigma) (HE:forall i,erase (mu i)=sigma i)
  (HG:forall i,GarbageSafe D (mu i) r) (HC:CoveredImages r G D sigma mu).

(** A literal product/lambda body uses the declaration produced by its
    annotation call. Its coverage is computed from this call's own result. *)
Theorem declaration A a (P:typ G A (𝓤 a)) m b : normalb A=true -> binder (memory_replace mu (lean P)) b m ->
  exists A' (Q:typ D A' (𝓤 a)) (N:normalb A'=true),replace_nf r A sigma=Some A' /\
    edge r (point D W m) r (point (D&A') (wf_extend D A' a Q N) b).
Proof.
  intros HA B; destruct (fused r _ _ _ _ P) as [HT cover].
  destruct (sorted_subcall _ _ _ _ _ HT HA _ _ _ W E) as [A' [eq [N [Q]]]].
  exists A',Q,N; split; [exact eq|eapply bound_body; [exact B|]].
  exact (cover HA _ D sigma mu W E HE HG HC _ _ Q eq).
Qed.

(** The starting raw replacement is bounded using original rank safety.
    This initialization needs no completed worker call or result coverage. *)
Theorem typed_initial t T (P:typ G t T) R h : normalb t=true -> r<=R ->
  wf_supported R W -> context_fields W<=cap R h -> context_scopes W<=cap R h ->
  memory_nodes (lean P)<=cap R h -> (forall i,memory_nodes (mu i)<=cap R h) ->
  S (literals (lean P))<=R -> (forall i,S (literals (mu i))<=R) ->
  resources R (h+R+33) (point D W (memory_replace mu (lean P))).
Proof.
  intros HN Hr HW HF HS M I L LI.
  pose proof (derived_normal _ _ _ _ _ _ _ P mu HN W (environment_ext _ _ _ _ _ _ _ HE E) HG) as NN.
  pose proof (cap_seed R h) as C.
  pose proof (memory_replace_nodes _ (lean P) _ mu (cap R h) ltac:(lia) I) as NZ.
  assert (terminal:memory_nodes (memory_rounds (S r) (memory_replace mu (lean P)))<=cap R (h+R+17)).
  { eapply Nat.le_trans;[apply memory_rounds_nodes|].
    eapply Nat.le_trans; [|apply cap_profile]. eapply Nat.le_trans;[apply tower_monotone|apply tower_height_monotone;lia].
    assert (memory_nodes (lean P)*cap R h<=cap R h*cap R h) by (apply Nat.mul_le_mono_r;exact M);lia. }
  assert (mono:cap R h<=cap R (h+R+33)) by (apply cap_mono;lia).
  split.
  - intros v V;pose proof (normal_form_bounds_reduct _ _ _ _ (memory_rounds_reduces _ _ _) NN V).
    pose proof (context_root _ _ W).
    pose proof (cap_linear R (h+R+17)).
    assert (cap R h<=cap R (h+R+17)) by (apply cap_mono;lia).
    replace (h+R+33) with ((h+R+17)+16) by lia;lia.
  - assert (literals (memory_replace mu (lean P))<=R-1).
    { apply replacement_upper;[lia|intro i;specialize (LI i);lia]. }
    repeat split;assumption||lia.
Qed.
End Incoming.

Lemma generated_premise q n (D:Ctx nat n) (W:wf D) f x Ann body A B
  (PF:typ D (lam Ann body) (Π A B)) u (PU:typ D u A) :
  MemoryFieldCoverage.MemoryFieldCoverage.covers (canonical PF) (memory_rounds (S(S q)) f) ->
  MemoryFieldCoverage.MemoryFieldCoverage.covers (canonical PU) (memory_rounds (S(S q)) x) ->
  normalb (lam Ann body)=true -> normalb u=true ->
  exists Pt:typ (D&A) body B,edge (S q) (point D W (MApp f x)) q
    (point D W (memory_subst (lean Pt) (canonical PU))).
Proof.
  intros CF CU NF NU;dependent elimination PF as [typ_lambda D Ann body A B da a b PA er PAn PB NB Pt].
  exists Pt;exact (generated q _ D W f x Ann body A B da a b PA er PAn PB NB Pt u PU CF CU NF NU).
Qed.

Section Reset.
Context {k n} (G:Ctx nat k) (D:Ctx nat n) (W:wf D) q (sigma:Fin k->Term nat n) (mu:Fin k->memory n)
  (E:Environment (S q) G D sigma) (HE:forall i,erase (mu i)=sigma i)
  (HG:forall i,GarbageSafe D (mu i) (S q)) (HC:CoveredImages (S q) G D sigma mu).

Theorem generated_from_operands f x A B (Pf:typ G f (Π A B)) (Px:typ G x A) Ann body :
  normalb f=true -> normalb x=true -> replace_nf (S q) f sigma=Some (lam Ann body) ->
  exists U A' B' (Pbody:typ (D&A') body B') (PU:typ D U A'),
    replace_nf (S q) x sigma=Some U /\ replace_nf (S q) A sigma=Some A' /\
    replace_nf (S q) B (transpose sigma)=Some B' /\
    edge (S q) (point D W (MApp (memory_replace mu (lean Pf)) (memory_replace mu (lean Px)))) q
      (point D W (memory_subst (lean Pbody) (canonical PU))).
Proof.
  intros Hf Hx EF.
  destruct (fused (S q) _ _ _ _ Pf) as [fun_t fun_c],(fused (S q) _ _ _ _ Px) as [arg_t arg_c].
  destruct (fun_t Hf _ D sigma W E) as [F [V [EV [FT [[Fcert] _]]]]].
  rewrite EF in EV;injection EV as <-.
  change (match replace_nf (S q) A sigma,replace_nf (S q) B (transpose sigma) with
    Some X,Some Y=>Some (Π X Y)|_,_=>None end=Some V) in FT.
  destruct (replace_nf (S q) A sigma) as [A'|] eqn:EA; [|discriminate].
  destruct (replace_nf (S q) B (transpose sigma)) as [B'|] eqn:EB; [|discriminate].
  injection FT as <-.
  destruct (arg_t Hx _ D sigma W E) as [U [T [EU [ET [[PU] _]]]]];rewrite EA in ET;injection ET as <-.
  pose proof (fun_c Hf _ D sigma mu W E HE HG HC _ _ Fcert EF) as CF.
  pose proof (arg_c Hx _ D sigma mu W E HE HG HC _ _ PU EU) as CU.
  pose proof (replacement_normal _ _ _ _ _ _ Hf (environment_normal _ _ _ _ E) EF) as NF.
  pose proof (replacement_normal _ _ _ _ _ _ Hx (environment_normal _ _ _ _ E) EU) as NU.
  destruct (generated_premise q _ D W _ _ _ _ _ _ Fcert _ PU CF CU NF NU) as [Pt lower].
  exists U,A',B',Pt,PU;repeat split;assumption.
Qed.
(** The two visible operands are reached through the literal Keep fields
    of the actual application typing certificate. *)
Theorem generated_application f x A B C dx X a b dc
  (Pf:typ G f (Π A B)) (Px:typ G x A) (PX:typ G X A) (PA:typ G A (𝓤 a))
  (PB:typ (G&A) B (𝓤 b)) (PC:typ G C (𝓤 b)) NC RX RC Ann body :
  let P:=typ_application G f x A B C dx X a b dc Pf Px PX PA PB PC NC RX RC in
  normalb f=true -> normalb x=true -> replace_nf (S q) f sigma=Some (lam Ann body) ->
  exists U A' B' (Pbody:typ (D&A') body B') (PU:typ D U A'),
    replace_nf (S q) x sigma=Some U /\ replace_nf (S q) A sigma=Some A' /\
    replace_nf (S q) B (transpose sigma)=Some B' /\
    path (S q) (point D W (memory_replace mu (lean P))) q
      (point D W (memory_subst (lean Pbody) (canonical PU))).
Proof.
  intros P NF NX EF.
  destruct (generated_from_operands _ _ _ _ Pf Px _ _ NF NX EF)
    as (U & A' & B' & Pt & PU & EU & EA & EB & lower).
  exists U,A',B',Pt,PU;split;[exact EU|split;[exact EA|split;[exact EB|]]].
  eapply follow;[|exact lower];cbn [P lean memory_replace].
  eapply follow;[eapply follow;[apply start|apply field,keep_value]|apply field,keep_value].
Qed.
End Reset.

Section Binary.
Variable c:StructuralCodes.code.
Variable HC:ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A:Term nat 0.
Variable E:ExplicitProofChecker.ExplicitProofChecker.claim c=ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
  (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let original:=CompletedMemoryInitialization.CompletedMemoryInitialization.initial_memory c HC t A E.
Variable p:nat.
Let L:=ProofBinaryCodec.bitlength p.
Let R:=L+3.
Let h:=6*L+63.
Lemma binary_start : ProofBinaryCodec.decode p=Some c -> resources R h (point ε wf_empty original).
Proof.
  intro dec;assert (lit:literals original<=L+2).
  { apply BinaryPartialWorkerCodes.BinaryPartialWorkerCodes.complete_literals;[|intro i;inversion i].
    eapply Nat.le_trans;[apply BinaryPartialWorkerCodes.BinaryPartialWorkerCodes.certificate_literals|].
    destruct (ExplicitTranslationExecution.binary_data c HC 0 ε t A E p dec) as [_ [rank _]];unfold L;lia. }
  cbn [resources context_scopes context_fields wf_supported];split.
  - intros v V;eapply Nat.le_trans; [exact (CompletedMemoryInitialization.CompletedMemoryInitialization.binary_descendants
      c HC t A E p _ dec V)|unfold h,L,cap; apply tower_monotone;lia].
  - pose proof (cap_seed R h);unfold R in *;repeat split;exact I||lia.
Qed.

Theorem binary_path r j s : ProofBinaryCodec.decode p=Some c -> path r (point ε wf_empty original) j s ->
  resources R (h+(r-j)*cost R) s.
Proof. intros dec walk;eapply uniform;[exact walk|exact (binary_start dec)]. Qed.
End Binary.
End WorkerBodyExecution.
Print Assumptions WorkerBodyExecution.declaration.
Print Assumptions WorkerBodyExecution.typed_initial.
Print Assumptions WorkerBodyExecution.generated_application.
Print Assumptions WorkerBodyExecution.binary_path.
