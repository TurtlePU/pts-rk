From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors
  RAMDeclarations RAMScopeLanes Paths TheoremFile ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor
  ParallelJudgments RecordRequests RecordDecision FieldChecks FileDecision FileBindings.
Import ListNotations.

Lemma count_eq f : ParallelJudgments.entries f=CompactScope.entries f.
Proof. induction f;cbn [ParallelJudgments.entries CompactScope.entries];congruence. Qed.
Definition addresses xs D base f := forall j,j<CompactScope.entries f ->
  statement_pos D j=statement_address xs base (CompactScope.entries f) j.
Lemma earlier xs D base f c T : addresses xs D base (next_entry f c T) -> addresses xs D (S base) f.
Proof.
  unfold addresses;intros A j J;rewrite A by (cbn [CompactScope.entries];lia).
  unfold statement_address,proof_address,entry_address;cbn [CompactScope.entries].
  replace (base+(S (CompactScope.entries f)-S j)) with (S base+(CompactScope.entries f-S j)) by lia;reflexivity.
Qed.
Lemma known_entries xs D p f : placed xs p (library_node f) -> addresses xs D p f ->
  holds_global xs D (CompactScope.entries f) (declarations f).
Proof.
  intros X A j J;rewrite A by auto.
  destruct (file_independence f) as [_ [K _]];rewrite <-K.
  apply (global_statement _ _ _ _ X J).
Qed.
Theorem file_ranges xs D a : framed_region xs -> reads_raw xs a -> reads_proofs xs a -> reads_paths xs a ->
  (forall p,local_type D p=local_pointer xs p) -> forall f base,
  placed xs base (library_node f) -> slots xs base [] -> addresses xs D base f -> scoped_file f=true ->
  (every (physical_bit xs D a) base (nodes (library_node f)) <-> forallb bit_of (requests f)=true).
Proof.
  intros F R E P Loc;induction f as [|f IH c T];intros b X S A V.
  - rewrite leaf_check;unfold physical_bit,at_record,at_node;rewrite (known_tag _ _ _ X);reflexivity.
  - assert (FC:forall i y,nth_error (children_of (library_node (next_entry f c T))) i=Some y ->placed xs (child xs b i) y)
      by (intros;eapply (located_child _ _ _ _ _ X);assumption).
    pose proof (FC 0 (library_node f) eq_refl) as U;pose proof (FC 1 (proof_node c) eq_refl) as Y;
      pose proof (FC 2 (raw_node T) eq_refl) as Z.
    pose proof (slot_child _ _ _ 0 _ F (proj2 (file_form _)) X S ltac:(cbn;lia)) as S0.
    pose proof (slot_child _ _ _ 1 _ F (proj2 (file_form _)) X S ltac:(cbn;lia)) as S1.
    cbn [library_node top increment Nat.eqb Nat.b2n] in S0,S1.
    pose proof (earlier _ _ _ _ _ _ A) as B.
    change (addresses xs D (child xs b 0) f) in B.
    cbn [scoped_file] in V;repeat rewrite andb_true_iff in V;destruct V as [[V Q] H].
    pose proof (known_entries _ _ _ _ U B) as Glob.
    pose proof (proof_environment _ _ _ _ F E Loc c _ [] blank_bank Y Q S1 (no_bindings a)) as Env.
    pose proof (descriptor_agreement _ _ _ _ _ _ _ _ _ F R E Glob Env Q Y) as Class.
    pose proof (proof_checks _ _ _ _ _ F R E P Glob c _ _ _ Env Q Y) as Check.
    cbn [library_node];rewrite (three _ _ _ _ _ _ _ X);unfold field_checked;rewrite (IH _ U S0 B V),Check.
    pose proof (trivial_raw _ D a _ _ Z) as Raw.
    unfold physical_bit,at_record,at_node at 1;rewrite (known_tag _ _ _ X).
    cbn [requests top library_node forallb test bit_of value fetch];unfold direct_agreement in Class;rewrite Class,(R _ _ Z).
    rewrite forallb_app;repeat rewrite andb_true_iff;tauto.
Qed.
Definition record_bit xs D a:=forallb (physical_bit xs D a) (seq 0 (length xs)).
Theorem file_agreement xs a f :
  CompactRecords.represents xs f -> scoped_file f=true -> reads_raw xs a -> reads_proofs xs a -> reads_paths xs a ->
  record_bit xs (file_indices xs (CompactScope.entries f)) a = accepted (out (verify f)).
Proof.
  intros X V R E P;pose proof X as F;destruct F as [F _];apply framing_exact in F.
  pose proof (every_record _ _ F) as Reg;apply file_offsets in X;
  assert (W:placed xs 0 (library_node f)) by (exists [];now rewrite X).
  pose proof (file_ranges xs (file_indices xs (CompactScope.entries f)) a Reg R E P (fun _=>eq_refl) f 0 W
    (no_slots xs) (fun _ _=>eq_refl) V) as C.
  pose proof (proj2 (proj2 (file_independence f))) as Acc.
  assert (N:length xs=nodes (library_node f)) by (rewrite X,emitted_size;cbn [length];lia).
  apply eq_true_iff_eq;unfold record_bit;rewrite forallb_forall,Acc,<-C;unfold every;split;
    [intros H i I;apply H;apply in_seq;lia|intros H i I;apply in_seq in I;apply H;lia].
Qed.
