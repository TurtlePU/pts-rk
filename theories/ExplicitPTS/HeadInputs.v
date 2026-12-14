From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
  Paths ClosedTarget CompactMachine CompactScope CompactRecords CompactViews ParallelJudgments RecordRequests RecordDecision FileBindings FileDecision
  PhysicalHeads RankLayout ParallelRanks.
Import ListNotations.

(** Every pushed declaration is the erasure of a real, scoped domain.
    This supplies the physical root token at a variable, even after any
    number of intervening casts or irrelevant syntactic ancestors. *)
Definition sources xs (env:list nat) (L:CompactMachine.bank) :=forall i k,nth_error env i=Some k ->
  exists c g h,placed xs (S k) (proof_node c) /\ scoped_code g h c=true /\ erase c=L (length env-S i).
Lemma sources_push xs env L p c g h : sources xs env L ->placed xs (S p) (proof_node c) -> scoped_code g h c=true ->
  sources xs (p::env) (store L (length env) (erase c)).
Proof.
  intros U X V [|i] k K;cbn [length nth_error] in *;unfold store.
  - injection K as <-;exists c,g,h;replace (S (length env)-1) with (length env) by lia;rewrite Nat.eqb_refl;auto.
  - destruct (U i k K) as [v [a [b [Y [Z W]]]]];exists v,a,b;split;auto;split;auto.
    assert (I:i<length env) by (apply nth_error_Some;congruence).
    change (erase v=if length env-S i=?length env then erase c else L (length env-S i)).
    rewrite (proj2 (Nat.eqb_neq (length env-S i) (length env)) ltac:(lia));exact W.
Qed.
Lemma known_variable xs p env L k : slots xs p env ->sources xs env L -> p<length xs ->k<length env ->
  erased_head xs (S (binder xs p k))=head_of (L (length env-S k)).
Proof.
  intros S U P I;destruct (nth_error env k) as [b|] eqn:N;[|apply nth_error_None in N;lia].
  destruct (U k b N) as [c [g [h [X [V W]]]]];rewrite (proj1 (lookup_slot xs p env k b S N P)),(first_head _ _ _ _ _ X V),W;reflexivity.
Qed.
Lemma terminal_rank xs D p g env L G c :
  holds_global xs D g G -> slots xs p env -> sources xs env L ->
  placed xs p (proof_node c) ->scoped_code g (length env) c=true ->
  (forall a b,c<>product_code a b) ->
  rank_before xs D p=demand_rank (materialize (classifier (plan_code c (length env) L G))).
Proof.
  intros Glob S U X V NP;pose proof (located_size _ _ _ X);pose proof (nonempty_size (proof_node c)).
  pose proof (slot_depth _ _ _ S) as Depth;
    assert (Field:forall i y,nth_error (children_of (proof_node c)) i=Some y ->placed xs (child xs p i) y)
    by (intros;eapply (located_child _ _ _ _ _ X);eauto).
  unfold rank_before;rewrite (known_tag _ _ _ X);destruct c;cbn [proof_node top plan_code classifier materialize] in *.
  - destruct name;cbn [scoped_code scoped_name] in V;try discriminate;cbn [top read_occ demand_rank head_rank];rewrite <-?Depth.
    + rewrite (raw_head_at _ _ _ (Glob _ (proj1 (Nat.ltb_lt _ _) V))),as_rank;reflexivity.
    + rewrite V;cbn [demand_rank head_rank];rewrite (known_variable _ _ _ _ _ S U ltac:(lia) (proj1 (Nat.ltb_lt _ _) V)),as_rank;reflexivity.
  - reflexivity.
  - exfalso;apply (NP c1 c2);reflexivity.
  - reflexivity.
  - cbn [scoped_code] in V;repeat rewrite andb_true_iff in V.
    cbn [demand_rank];rewrite root_beta,erased_plan,(raw_head_at _ _ _ (Field 1 (raw_node B) eq_refl)),
      (first_head _ _ _ g (length env) (Field 3 (proof_node c2) eq_refl) ltac:(tauto));reflexivity.
  - cbn [scoped_code] in V;repeat rewrite andb_true_iff in V;rewrite (first_head _ _ _ g (length env) (Field 1 (proof_node c2) eq_refl) ltac:(tauto)),
       as_rank,erased_plan;reflexivity.
  - cbn [scoped_code] in V;apply andb_true_iff in V as [I C];apply Nat.ltb_lt in I;pose proof (Glob id I) as St.
    rewrite (ordinary_pi _ _ _ St);destruct (G id) as [r|j|k|o A B];try destruct o;try reflexivity.
    cbn [demand_rank classifier materialize];rewrite root_beta,erased_plan,(raw_head_at _ _ _ (located_child _ _ _ 1 (raw_node B) St eq_refl)),
      (first_head _ _ _ g (length env) (Field 0 (proof_node c) eq_refl) C);reflexivity.
Qed.
Theorem physical_events xs D g G : framed_region xs ->holds_global xs D g G ->
  forall c p env L,placed xs p (proof_node c) ->slots xs p env ->sources xs env L ->
  scoped_code g (length env) c=true ->
  core xs (rank_before xs D) p (nodes (proof_node c))=events (rank_expression (classifier (plan_code c (length env) L G))).
Proof.
  intros F Glob;induction c;intros p env L X S U V.
  all: try (rewrite (terminal_core _ _ _ _ F (proj2 (proof_form _)) X) by (try destruct name;reflexivity);
     rewrite (terminal_rank _ _ _ _ _ _ _ _ Glob S U X V ltac:(discriminate));
     cbn [events plan_code classifier rank_expression materialize];try reflexivity).
  - cbn [scoped_code] in V;apply andb_true_iff in V as [A B].
    assert (C:placed xs (child xs p 0) (proof_node c1)) by (eapply (located_child _ _ _ _ _ X);reflexivity).
    assert (D':placed xs (child xs p 1) (proof_node c2)) by (eapply (located_child _ _ _ _ _ X);reflexivity).
    pose proof (slot_child _ _ _ 0 _ F (proj2 (proof_form _)) X S ltac:(cbn;lia)) as S0.
    pose proof (slot_child _ _ _ 1 _ F (proj2 (proof_form _)) X S ltac:(cbn;lia)) as S1.
    specialize (IHc1 _ env L C S0 U A).
    specialize (IHc2 _ (p::env) _ D' S1 (sources_push _ _ _ _ _ _ _ U C A) B).
    assert (K: child xs p 1=Datatypes.S p+nodes (proof_node c1)) by (apply (located_end _ _ _ C)).
    cbn [proof_node plan_code classifier rank_expression events];rewrite erased_plan;
      rewrite (product_core _ _ _ _ _ F (proj2 (proof_form (product_code c1 c2))) X);
      rewrite K in IHc2;exact (f_equal2 (fun u v=>down::u++up::v) IHc1 IHc2).
  - destruct (G id) as [r|j|k|o A B];try destruct o;reflexivity.
Qed.
