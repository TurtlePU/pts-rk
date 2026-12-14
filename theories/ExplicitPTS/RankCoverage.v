From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords RecordRequests RecordDecision FileDecision FileBindings FileClass
  ParallelJudgments RankLayout FileRanks HeadInputs MarkedCursor.
Import ListNotations.

Definition agree (u v:option nat):= match u,v with Some i,Some j=>i=?j|None,None=>true|_,_=>false end.
Lemma agree_spec u v:agree u v=true <->u=v.
Proof. destruct u,v;cbn [agree];try (split;intros;congruence);rewrite Nat.eqb_eq;split;congruence. Qed.
Definition relevant xs D a h p :=match tag_at xs p with Some ePi=>agree (computed xs D h p) (read_rank xs D a p)|_=>true end.
Section Coverage.
Variable xs:list record.
Variable D:indices.
Variable a:arrays.
Variable h:nat.
Let ok:=relevant xs D a h.
Lemma raw t : forall p,placed xs p (raw_node t) ->every ok p (nodes (raw_node t)).
Proof.
  induction t;intros p X;try destruct o;pose proof (known_tag _ _ _ X) as T;cbn [raw_node top] in T;
    cbn [raw_node] in X |- *.
  all: first [apply leaf_check;unfold ok,relevant;rewrite T;reflexivity
             |apply two with (xs:=xs);[exact X|split;[unfold ok,relevant;rewrite T;reflexivity|]]].
  all: split;unfold field_checked;[apply IHt1|apply IHt2];eapply (located_child _ _ _ _ _ X);reflexivity.
Qed.
Lemma arrows_ok arr : forall p,placed xs p (arrows_node arr) -> every ok p (nodes (arrows_node arr)).
Proof.
  induction arr as [|[k t] ts IH];intros p X;pose proof (known_tag _ _ _ X) as J;
    cbn [arrows_node] in X |- *;[apply leaf_check|apply two with (xs:=xs);[exact X|]];cbn [arrows_node top] in J;
    unfold ok,relevant at 1;rewrite J;[reflexivity|split;[reflexivity|]];
    split;unfold field_checked;[apply raw|apply IH];eapply (located_child _ _ _ _ _ X);reflexivity.
Qed.
Lemma path_ok l p : placed xs p (trail_node l) -> every ok p (nodes (trail_node l)).
Proof.
  intro X;pose proof (known_tag _ _ _ X) as J;apply two with (xs:=xs);[exact X|];split;
    [unfold ok,relevant;rewrite J;reflexivity|].
  split;unfold field_checked;[apply raw|apply arrows_ok];eapply (located_child _ _ _ _ _ X);reflexivity.
Qed.
Variable N:length xs<=2^h.
Variable F:framed_region xs.
Variable R:reads_raw xs a.
Variable E:reads_proofs xs a.
Variable LP:forall j,local_type D j=local_pointer xs j.
Theorem proof_coverage g G : holds_global xs D g G ->forall c p env L,
  placed xs p (proof_node c) -> scoped_code g (length env) c=true ->slots xs p env ->
  sources xs env L ->bank_agrees a env L ->every ok p (nodes (proof_node c)).
Proof.
  intro Glob;induction c;intros p env L X V Slots U K.
  all: assert (Root:ok p=true) by (unfold ok,relevant;pose proof (proof_rank xs D a h g G _ p env L N F R E Glob LP X Slots U K V) as Q;
    destruct (tag_at xs p) as [t|];try destruct t;try reflexivity;now apply agree_spec).
  all: match type of X with placed _ _ (proof_node ?c)=>
    assert (Field:forall i y,nth_error (children_of (proof_node c)) i=Some y ->placed xs (child xs p i) y)
      by (intros;eapply (located_child _ _ _ _ _ X);assumption);
    pose proof (slot_child xs p _ 0 env F (proj2 (proof_form c)) X Slots) as S0;
    pose proof (slot_child xs p _ 1 env F (proj2 (proof_form c)) X Slots) as S1;
    pose proof (slot_child xs p _ 2 env F (proj2 (proof_form c)) X Slots) as S2;
    pose proof (slot_child xs p _ 3 env F (proj2 (proof_form c)) X Slots) as S3 end.
  all: cbn [scoped_code] in V;repeat rewrite andb_true_iff in V;
    cbn [children_of proof_node top increment length Nat.eqb Nat.b2n] in S0,S1,S2,S3;
    cbn [proof_node] in X |- *;try destruct name;
    first [rewrite leaf_check |rewrite (two _ _ _ _ _ _ X) |rewrite (one _ _ _ _ _ X)
          |rewrite (three _ _ _ _ _ _ _ X) |rewrite (four _ _ _ _ _ _ _ _ X)];
    unfold field_checked;try exact Root;repeat split;try exact Root.
  all: try solve [apply raw;apply Field;reflexivity|apply path_ok;apply Field;reflexivity].
  all: try solve [eapply IHc1 with (env:=env) (L:=L) || eapply IHc2 with (env:=env) (L:=L) || eapply IHc with (env:=env) (L:=L);
    first [apply Field;reflexivity|assumption|tauto|apply S0;lia|apply S1;lia|apply S2;lia|apply S3;lia]].
  all: pose proof (Field 0 (proof_node c1) eq_refl) as Dom;
    eapply IHc2 with (env:=p::env) (L:=CompactMachine.store L (length env) (RecordRequests.erase c1)).
  all: try solve [apply Field;reflexivity|cbn [length];tauto|apply S1;lia|apply S2;lia].
  all: try solve [apply (sources_push xs env L p c1 g (length env) U Dom);tauto].
  all: apply first_binding;[exact K|apply (E _ _ Dom);exists g,(length env);tauto].
Qed.
End Coverage.

Lemma library_coverage xs D a h : length xs<=2^h ->framed_region xs ->reads_raw xs a ->reads_proofs xs a ->
  (forall j,local_type D j=local_pointer xs j) ->forall f b,
  placed xs b (library_node f) ->slots xs b [] ->addresses xs D b f ->scoped_file f=true ->
  every (relevant xs D a h) b (nodes (library_node f)).
Proof.
  intros N F R E Loc;induction f as [|f IH c T];intros b X S A V.
  - rewrite leaf_check;unfold relevant;rewrite (known_tag _ _ _ X);reflexivity.
  - assert (FC:forall i y,nth_error (children_of (library_node (next_entry f c T))) i=Some y ->placed xs (child xs b i) y)
      by (intros;eapply (located_child _ _ _ _ _ X);assumption).
    pose proof (FC 0 (library_node f) eq_refl) as U;pose proof (FC 1 (proof_node c) eq_refl) as Y.
    pose proof (slot_child _ _ _ 0 _ F (proj2 (file_form _)) X S ltac:(cbn;lia)) as S0.
    pose proof (slot_child _ _ _ 1 _ F (proj2 (file_form _)) X S ltac:(cbn;lia)) as S1.
    cbn [library_node top increment Nat.eqb Nat.b2n] in S0,S1.
    pose proof (earlier _ _ _ _ _ _ A) as B;change (addresses xs D (child xs b 0) f) in B.
    pose proof (known_entries _ _ _ _ U B) as Glob.
    cbn [scoped_file] in V;repeat rewrite andb_true_iff in V;destruct V as [[V Q] H].
    rewrite (three _ _ _ _ _ _ _ X);unfold field_checked;split;[unfold relevant;rewrite (known_tag _ _ _ X);reflexivity|].
    split;[apply (IH _ U S0 B V)|];split;[|apply raw,FC;reflexivity].
    eapply proof_coverage with (env:=[]) (L:=blank_bank);try eassumption;auto using no_bindings.
    intros [|i] z Z;discriminate.
Qed.
Lemma rank_sources xs D a h : (every (relevant xs D a h) 0 (length xs)) ->forall p,
  contents a (computed xs D h) (source xs D p)=contents a (read_rank xs D a) (source xs D p).
Proof.
  intros V p;unfold source;destruct (tag_at xs p) as [t|] eqn:T;[destruct t|];try reflexivity;
    repeat (match goal with |-context[if ?v then _ else _]=>destruct v end);try reflexivity.
  assert (I:p<length xs) by (unfold tag_at in T;destruct (nth_error xs p) eqn:B;[apply nth_error_Some;congruence|discriminate]).
  specialize (V p ltac:(lia));unfold relevant in V;rewrite T in V;apply agree_spec in V;cbn [contents];now rewrite V.
Qed.
Theorem file_with_computed_ranks xs a f h :
  length xs<=2^h ->CompactRecords.represents xs f ->scoped_file f=true ->reads_raw xs a ->reads_proofs xs a ->reads_paths xs a ->
  let D:=file_indices xs (CompactScope.entries f) in
  forallb (at_record xs D a (computed xs D h)) (seq 0 (length xs))=accepted (out (verify f)).
Proof.
  intros N X V R E P D;pose proof (file_agreement xs a f X V R E P) as Check;fold D in Check;rewrite <-Check.
  pose proof X as F;destruct F as [F _];apply framing_exact in F;pose proof (every_record _ _ F) as Reg;
    apply file_offsets in X;assert (W:placed xs 0 (library_node f)) by (exists [];now rewrite X).
  pose proof (library_coverage xs D a h N Reg R E (fun _=>eq_refl) f 0 W (no_slots xs) (fun _ _=>eq_refl) V) as C.
  assert (Len:length xs=nodes (library_node f)) by (rewrite X,emitted_size;cbn;lia).
  rewrite <-Len in C;pose proof (rank_sources _ _ _ _ C) as S.
  assert (Q:forall d,test xs D a (computed xs D h) d=test xs D a (read_rank xs D a) d).
  { intros [];cbn [test];now rewrite ?S. }
  unfold record_bit,FieldChecks.physical_bit,at_record;induction (seq 0 (length xs));cbn [forallb];auto.
  rewrite IHl;f_equal;induction (at_node xs D a0);cbn [forallb];auto;now rewrite Q,IHl0.
Qed.
