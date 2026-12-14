(** Reconstruct bounded complete auxiliary memory from a shared Horn table.
    The bound depends on local instance codes, not on an assumed bound for an
    expanded auxiliary proof. Source-length bounds for those codes remain a
    separate obligation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes NativeProofCodes
  PositiveNormalizationCertificates PositiveNormalizationReadback
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedTypingMemoryUnique
  PositiveNormalizationMemory NormalizedHornRules NormalizedHornCoverage
  NormalizedHornUniverse NormalizedHornProgramBounds FiniteHornClosure FiniteHornExecution FiniteHornTables
  ElementaryTowerEnvelopes.
Module NormalizedHornMemoryBounds.
Import ContextLookupCodes.ContextLookupCodes ExplicitRuleCodes.ExplicitRuleCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique
  PositiveNormalizationMemory.PositiveNormalizationMemory
  NormalizedHornRules.NormalizedHornRules NormalizedHornCoverage.NormalizedHornCoverage
  NormalizedHornUniverse.NormalizedHornUniverse NormalizedHornProgramBounds.NormalizedHornProgramBounds.
Import ListNotations.

Definition bounded_meaning K j:Prop:=match j with
| Judgment (ContextJudgment G)=>exists W:wf G,memory_nodes (context_memory W)<=K
| Judgment (TypingJudgment G t T)=>exists P:typ G t T,memory_nodes (typing_memory P)<=K
| Judgment (EqualityJudgment _ _ _ _)=>False
| ReadNormal t d v=>readN t d=Some v
| ReadAtomic t d v=>readA t d=Some v end.
Lemma meaning_mono K L j : K<=L -> bounded_meaning K j -> bounded_meaning L j.
Proof. intros HK;destruct j as [j| | ];[destruct j| | ];cbn [bounded_meaning];intros H;try exact H;destruct H as [P HP];exists P;lia. Qed.
Lemma fact_inflates F : F<=fact_bound F.
Proof. pose proof (proj1 (magnitude_inflates F));unfold fact_bound;cbn [Nat.pow];nia. Qed.

Theorem rule_memory i F K : code_size (encode_instance i)<=F -> valid i=true ->
  Forall (bounded_meaning K) (inputs i) -> bounded_meaning (16*(K+fact_bound F+1)) (output i).
Proof.
  intros HF HV HP;pose proof (proj1 (instance_facts _ _ HF)) as HO;
    pose proof (fact_inflates F) as FB.
  destruct i;cbn [valid inputs output bounded_meaning context typing] in *.
  all:repeat match goal with H:Forall _ (_::_) |- _=>inversion H;subst;clear H end.
  all:cbn [bounded_meaning context typing] in *.
  all:repeat match goal with H:exists _,_ |- _=>destruct H end.
  - exists wf_empty;cbn [context_memory memory_nodes];lia.
  - match goal with P:typ G A (𝓤 a) |- _=>exists (wf_extend G A a P HV) end.
    cbn [context_memory memory_nodes];unfold memory_shift;rewrite memory_rename_nodes;lia.
  - match goal with W:wf G |- _=>exists (typ_sort G i W) end.
    cbn [typing_memory memory_nodes];lia.
  - match goal with W:wf G |- _=>exists (typ_variable G i W) end.
    pose proof (term_nodes _ (G!!i));cbn [typing encode_fact encode_judgment code_size] in HO.
    cbn [typing_memory memory_nodes];rewrite embed_nodes;lia.
  - match goal with PA:typ G Ann (𝓤 a),PB:typ (G&A) B (𝓤 b),ER:readN Ann da=Some A |- _=>
      exists (typ_product G Ann B A da a b PA ER PB) end.
    pose proof (term_nodes _ A);cbn [encode_instance encode_list code_size] in HF.
    cbn [typing_memory memory_nodes];rewrite embed_nodes;lia.
  - match goal with PAnn:typ G Ann (𝓤 a),PA:typ G A (𝓤 a),PB:typ (G&A) B (𝓤 b),
      Pt:typ (G&A) t B,ER:readN Ann da=Some A |- _=>
      exists (typ_lambda G Ann t A B da a b PAnn ER PA PB HV Pt) end.
    cbn [typing_memory memory_nodes];lia.
  - match goal with Pf:typ G f (Π A B),Pu:typ G u A,PUN:typ G U A,
      PA:typ G A (𝓤 a),PB:typ (G&A) B (𝓤 b),PC:typ G C (𝓤 b),
      ER:readN u du=Some U,EC:readN (subst B U) dc=Some C |- _=>
      exists (typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HV ER EC) end.
    cbn [typing_memory memory_nodes];lia.
  - assumption.
  - cbn [readN];repeat match goal with H:readN _ _=Some _ |- _=>rewrite H end;reflexivity.
  - cbn [readN];destruct (witness_target t w) eqn:E;[|discriminate].
    apply NativeProofCodes.term_eqb_correct in HV;subst;assumption.
  - reflexivity.
  - reflexivity.
  - cbn [readA];repeat match goal with H:readN _ _=Some _ |- _=>rewrite H end;reflexivity.
  - cbn [readA];repeat match goal with H:readA _ _=Some _ |- _=>rewrite H end;
      repeat match goal with H:readN _ _=Some _ |- _=>rewrite H end;reflexivity.
Qed.
Definition bounded_label K x:=exists j,label j=x /\ bounded_meaning K j.
Lemma own_bounded K j : bounded_label K (label j) <-> bounded_meaning K j.
Proof. split;[intros [k [E H]];apply label_injective in E;subst;exact H|intro H;exists j;auto]. Qed.
Lemma label_mono K L x : K<=L -> bounded_label K x -> bounded_label L x.
Proof. intros HK [j [E H]];exists j;split;[exact E|eapply meaning_mono;eassumption]. Qed.

Definition factor F:=16*(fact_bound F+2).
Lemma factor_positive F : 1<=factor F.
Proof. unfold factor;lia. Qed.
Lemma memory_step_bound F K : 1<=K -> 16*(K+fact_bound F+1)<=factor F*K.
Proof. unfold factor;intro HK;nia. Qed.
Lemma power_positive F k : 1<=(factor F)^k.
Proof. pose proof (factor_positive F);apply Nat.le_trans with (m:=1^k);[rewrite Nat.pow_1_l;lia|apply Nat.pow_le_mono_l;lia]. Qed.

Theorem table_memory F rows : FiniteHornExecution.table (program (universe F)) rows ->
  Forall (bounded_label ((factor F)^(length rows+1))) (FiniteHornClosure.heads rows).
Proof.
  intro H;induction H as [|r rows HT IH HR HE];[constructor|].
  assert (HK:1<=(factor F)^(length rows+1)) by apply power_positive.
  assert (HM:(factor F)^(length rows+1)<=(factor F)^(length (r::rows)+1)).
  { apply Nat.pow_le_mono_r;[pose proof (factor_positive F);lia|cbn [length];lia]. }
  cbn [FiniteHornClosure.heads map];constructor.
  - unfold program in HR;apply in_map_iff in HR as [i [<- HI]].
    apply filter_In in HI as [HI HV].
    cbn [ground FiniteHornClosure.conclusion];apply own_bounded.
    eapply meaning_mono;[|apply rule_memory;[apply universe_fields,HI|exact HV|]].
    + eapply Nat.le_trans;[apply memory_step_bound,HK|].
      cbn [length];rewrite Nat.add_succ_l,Nat.pow_succ_r';reflexivity.
    + apply Forall_forall;intros j HJ;apply own_bounded.
      apply (proj1 (Forall_forall _ _) IH).
      apply (proj1 (FiniteHornClosure.enabled_spec _ _) HE).
      cbn [ground FiniteHornClosure.premises];apply in_map,HJ.
  - apply Forall_impl with (P:=bounded_label ((factor F)^(length rows+1)));[intros; eapply label_mono;eassumption|exact IH].
Qed.

Lemma program_count F : length (program (universe F))<=code_limit F.
Proof. unfold program;rewrite length_map;pose proof (filter_length valid (universe F));pose proof (universe_count F);lia. Qed.
Definition memory_bound F:=(factor F)^(code_limit F+1).
Theorem emitted_memory F j :
  FiniteHornTables.accepts (program (universe F))
    (FiniteHornTables.encode_table (fst (FiniteHornExecution.run (program (universe F))))) (label j)=true ->
  bounded_meaning (memory_bound F) j.
Proof.
  intro H;apply FiniteHornTables.emitted_exact in H;apply FiniteHornExecution.run_exact in H.
  apply own_bounded.
  pose proof (table_memory F _ (FiniteHornExecution.run_table _)) as HT.
  pose proof (proj2 (FiniteHornExecution.run_size (program (universe F)))) as HS.
  pose proof (program_count F) as HC.
  eapply label_mono;[|apply (proj1 (Forall_forall _ _) HT),H].
  unfold memory_bound;apply Nat.pow_le_mono_r;[pose proof (factor_positive F);lia|lia].
Qed.
Theorem derivable_memory F j : derivable (fun i=>code_size (encode_instance i)<=F) j ->
  bounded_meaning (memory_bound F) j.
Proof. intro H;apply emitted_memory,bounded_complete,H. Qed.
Corollary actual_typing_memory F n (G:Ctx nat n) t T (P:typ G t T) :
  derivable (fun i=>code_size (encode_instance i)<=F) (typing G t T) ->
  memory_nodes (typing_memory P)<=memory_bound F.
Proof.
  intro H;destruct (derivable_memory _ _ H) as [Q HQ].
  rewrite (typing_memory_unique _ _ _ _ P Q);exact HQ.
Qed.
Corollary actual_context_memory F n (G:Ctx nat n) (W:wf G) :
  derivable (fun i=>code_size (encode_instance i)<=F) (context G) ->
  memory_nodes (context_memory W)<=memory_bound F.
Proof.
  intro H;destruct (derivable_memory _ _ H) as [V HV].
  rewrite (proj1 (proj1 unique _ _ W V));exact HV.
Qed.

Import ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.
Definition memory_expression:=
  Power (Product (Constant 16)
    (Sum (Product (Constant 128)
      (Power (Sum (Product (Sum (Power (Constant 2) (Input 0)) (Constant 3))
        (Sum (Input 0) (Constant 1))) (Constant 1)) (Constant 4))) (Constant 2)))
    (Sum (Power (Constant 2) (Sum (Product (Constant 6) (Input 0)) (Constant 1))) (Constant 1)).
Theorem memory_tower F h seed : 128<=seed -> F<=tower h seed ->
  memory_bound F<=tower (h+48) (seed+16).
Proof.
  intros HC HF.
  assert (HI:forall i:nat,(fun _:nat=>F) i<=tower h seed) by exact (fun _=>HF).
  assert (HE:constants memory_expression<=seed).
  { eapply Nat.le_trans with (m:=128);[vm_compute;lia|exact HC]. }
  pose proof (expression_bound memory_expression h seed (fun _=>F) HI HE) as HB.
  change (memory_bound F<=tower (h+3*depth memory_expression) (seed+depth memory_expression)) in HB.
  eapply Nat.le_trans;[exact HB|].
  change (tower (h+3*depth memory_expression) (seed+depth memory_expression)<=tower (h+3*16) (seed+16)).
  apply envelope_mono;vm_compute;lia.
Qed.
End NormalizedHornMemoryBounds.
Print Assumptions NormalizedHornMemoryBounds.rule_memory.
Print Assumptions NormalizedHornMemoryBounds.table_memory.
Print Assumptions NormalizedHornMemoryBounds.emitted_memory.
Print Assumptions NormalizedHornMemoryBounds.derivable_memory.
Print Assumptions NormalizedHornMemoryBounds.actual_typing_memory.
Print Assumptions NormalizedHornMemoryBounds.actual_context_memory.
Print Assumptions NormalizedHornMemoryBounds.memory_tower.
