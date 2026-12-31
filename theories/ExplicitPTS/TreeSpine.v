From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords RecordRequests RecordDecision FieldChecks FileDecision FileBindings
  ParallelJudgments RAMCode RAMTree TreePlan.
Import ListNotations.

(** The context is represented as the right spine of products in scratch
    storage. Its edges are exactly the binder edges used for a term body.
    Each spine domain has a separate rank demand, and the final body
    is compared to the supplied type. *)
Fixpoint nest ds e:=match ds with []=>e|d::rest=>product_code d (nest rest e) end.
Definition next_pos xs p:=child xs p 1.
Definition position xs p j:=Nat.iter j (next_pos xs) p.
Definition own xs D a:=test xs D a (read_rank xs D a).
Definition rank_bits xs D a p k:=
  forallb (fun j=>own xs D a (sort_test (child xs (position xs p j) 0))) (seq 0 k).
Definition result_bit xs D a p k addr:=own xs D a (type_test (position xs p k) inline_field (single (raw_at addr))).
Definition physical xs D a p k addr:=
  forallb (physical_bit xs D a) (seq p (RAMFrameLanes.ends xs p-p)) &&
  rank_bits xs D a p k && result_bit xs D a p k addr.
Lemma rank_cons xs D a p k : rank_bits xs D a p (S k)=own xs D a (sort_test (child xs p 0)) && rank_bits xs D a (next_pos xs p) k.
Proof.
  unfold rank_bits;cbn [seq forallb];rewrite <-seq_shift;f_equal;apply eq_true_iff_eq.
  rewrite !forallb_forall;split.
  - intros A j J;specialize (A (S j) (in_map S _ _ J));unfold position in *;now rewrite Nat.iter_succ_r in A.
  - intros A i I;apply in_map_iff in I as [j [<- J]];unfold position;rewrite Nat.iter_succ_r;apply A,J.
Qed.
Definition append_domain g c:=let d:=plan_code c (TreePlan.height g) (local g) blank_bank in
  Telescope (S (TreePlan.height g)) (CompactMachine.store (local g) (TreePlan.height g) (erasure d))
    (wants_rank (classifier d)::obligations d++checks g).
Definition body_value g e T:=let q:=plan_code e (TreePlan.height g) (local g) blank_bank in
  forallb bit_of (wants_type (classifier q) inline_field T::obligations q++checks g).
Lemma physical_obligations xs D a p c : placed xs p (proof_node c) ->
  (forallb (physical_bit xs D a) (seq p (ends xs p-p))=true <->
    every (physical_bit xs D a) p (nodes (proof_node c))).
Proof.
  intro X;rewrite (located_end _ _ _ X);replace (p+nodes (proof_node c)-p) with (nodes (proof_node c)) by lia.
  unfold every;rewrite forallb_forall;split;intros H i I;apply H;[apply in_seq;lia|apply in_seq in I;lia].
Qed.
Theorem spine_checks xs D a ds e addr T : framed_region xs -> reads_raw xs a ->reads_proofs xs a ->reads_paths xs a ->
  (forall p,local_type D p=local_pointer xs p) ->placed xs addr (raw_node T) ->
  forall p env g,TreePlan.height g=length env ->slots xs p env ->bank_agrees a env (local g) ->
  placed xs p (proof_node (nest ds e)) ->scoped_code 0 (length env) (nest ds e)=true ->
  (physical xs D a p (length ds) addr && forallb bit_of (checks g)=true <-> body_value (fold_left append_domain ds g) e T=true).
Proof.
  intros F R E P Loc Z;assert (Glob:holds_global xs D 0 blank_bank) by (intros j J;lia).
  induction ds as [|d rest IH];intros b env g H S M X V.
  - cbn [nest] in X,V;pose proof (proof_environment _ _ _ _ F E Loc e b env _ X V S M) as Env.
    pose proof (proof_checks _ _ _ _ _ F R E P Glob e b _ _ Env V X) as B.
    pose proof (descriptor_agreement _ _ _ _ _ _ _ _ _ F R E Glob Env V X) as A.
    unfold physical,rank_bits,result_bit,own,body_value;cbn [length fold_left seq forallb position Nat.iter test value fetch bit_of];
    rewrite forallb_app,?andb_true_iff,physical_obligations by exact X;rewrite B,H,(R _ _ Z);unfold direct_agreement in A;change (position xs b 0) with b;rewrite A;tauto.
  - cbn [nest] in X,V;cbn [scoped_code] in V;apply andb_true_iff in V as [U V].
    pose proof (located_child _ _ _ 0 _ X eq_refl) as L;pose proof (located_child _ _ _ 1 _ X eq_refl) as Y.
    pose proof (slot_child _ _ _ 0 env F (proj2 (proof_form _)) X S ltac:(cbn;lia)) as S0.
    pose proof (slot_child _ _ _ 1 env F (proj2 (proof_form _)) X S ltac:(cbn;lia)) as S1.
    cbn [proof_node top increment Nat.eqb Nat.b2n] in S0,S1.
    pose proof (proof_environment _ _ _ _ F E Loc d _ env _ L U S0 M) as Env.
    pose proof (proof_checks _ _ _ _ _ F R E P Glob d _ _ _ Env U L) as Left.
    pose proof (descriptor_agreement _ _ _ _ _ _ _ _ _ F R E Glob Env U L) as Class.
    assert (New:bank_agrees a (b::env) (local (append_domain g d))).
    { cbn [append_domain local];rewrite H,erased_plan;apply first_binding;[exact M|apply (E _ _ L);eauto]. }
    pose proof (IH (next_pos xs b) (b::env) (append_domain g d) ltac:(cbn [append_domain TreePlan.height length];lia) S1 New Y V) as Rec.
    cbn [fold_left];rewrite <-Rec;unfold physical;rewrite !andb_true_iff,(physical_obligations _ _ _ _ _ X),(physical_obligations _ _ _ _ _ Y).
    rewrite (two _ _ _ _ _ _ X);unfold field_checked;fold (next_pos xs b);rewrite Left.
    cbn [length];rewrite rank_cons,andb_true_iff;unfold own at 1;cbn [test];unfold direct_agreement in Class;rewrite Class.
    unfold result_bit,position;rewrite Nat.iter_succ_r;cbn [append_domain checks forallb bit_of];rewrite forallb_app,!andb_true_iff,H,rank_shape.
    assert (Root:physical_bit xs D a b=true) by (unfold physical_bit,at_record,at_node;rewrite (known_tag _ _ _ X);reflexivity).
    tauto.
Qed.
