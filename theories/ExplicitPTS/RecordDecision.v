From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments ParallelRanks RankLayout RecordRequests.
Import ListNotations.

Definition test xs D a ranks d := let read p:=contents a ranks (source xs D p) in match d with
  | sort_test p=>match demand_rank (read p) with Some _=>true|None=>false end
  | type_test p _ t=>demand_value (read p) (value a t)
  | equality u v=>demand_value (Some (plain (fetch a u))) (fetch a v)
  | path_test l r=>out (path_compare (paths a l) (paths a r))
  | impossible=>false end.
Definition at_record xs D a ranks i:=forallb (test xs D a ranks) (at_node xs D i).
Definition every (b:nat->bool) p w:=forall i,p<=i<p+w -> b i=true.
Lemma interval_join b p n m : every b p (n+m) <-> every b p n /\ every b (p+n) m.
Proof. unfold every;split;[intros H;split;intros;apply H;lia|intros [A B] i R;destruct (Nat.lt_ge_cases i (p+n));[apply A|apply B];lia]. Qed.
Lemma interval_first b p n : every b p (S n) <-> b p=true /\ every b (S p) n.
Proof. unfold every;split;[intros A;split;[apply A;lia|intros;apply A;lia]|intros [A B] i R;destruct (Nat.eq_dec i p);[congruence|apply B;lia]]. Qed.
Definition empty_at xs D p := at_node xs D p=[].
Lemma inactive_range xs D x : forall p,placed xs p x -> (forall j,p<=j<p+nodes x ->
  match tag_at xs j with Some t=>fst (layout t)<>term /\ t<>Framing.entry|None=>True end) ->
  forall j,p<=j<p+nodes x -> empty_at xs D j.
Proof. intros p X H j I;specialize (H j I);unfold empty_at,at_node;destruct (tag_at xs j) as [t|];[destruct t|];cbn [layout fst] in H;intuition congruence. Qed.

(** Strictly local hypotheses for variable occurrences. The global signature
    is shared. Only the local environment changes down the codomain of a
    product and the body of a lambda. *)
Fixpoint environment xs a D p h L c : Prop :=
  levels RAMAncestors.binding xs p=h /\ holds_local a D p h L c /\
  match c with
  | product_code x y =>environment xs a D (child xs p 0) h L x /\
     environment xs a D (child xs p 1) (S h) (store L h (erase x)) y
  | lambda_code x _ y=>environment xs a D (child xs p 0) h L x /\
     environment xs a D (child xs p 2) (S h) (store L h (erase x)) y
  | application_code _ _ x y=>environment xs a D (child xs p 2) h L x /\ environment xs a D (child xs p 3) h L y
  | cast_code x y _ _=>environment xs a D (child xs p 0) h L x /\ environment xs a D (child xs p 1) h L y
  | use_code _ x=>environment xs a D (child xs p 0) h L x | _=>True end.
Definition boundary_rank xs D a p:=demand_rank (contents a (fun _=>None) (source xs D p)).
Definition records_rank xs D a p:=core xs (boundary_rank xs D a) p (ends xs p-p).
Definition read_rank xs D a p:=let rows:=records_rank xs D a p in
  match partial (PRAMProgram.output (value_stage rows)) (length rows) (PRAMScan.scan_depth (length rows)) 0 with
  | 0=>None | S r=>Some r end.

Lemma boundary_agreement xs D a p g h L G c :
  reads_raw xs a -> reads_proofs xs a -> holds_global xs D g G -> environment xs a D p h L c ->
  scoped_code g h c=true -> placed xs p (proof_node c) -> pi_tag (top (proof_node c))=false ->
  boundary_rank xs D a p=demand_rank (materialize (classifier (plan_code c h L G))).
Proof.
  intros R E Glob Env V X NP.
  assert (A:levels RAMAncestors.binding xs p=h /\ holds_local a D p h L c) by (destruct c;cbn [environment] in Env;tauto).
  destruct A as [H Loc]. unfold boundary_rank;rewrite (borrowed_at xs D a (fun _=>None) p g h L G c R E Glob Loc V X H);
   [reflexivity|intros u v ->;discriminate].
Qed.

Theorem rank_input xs D a g G :
  framed_region xs -> reads_raw xs a -> reads_proofs xs a -> holds_global xs D g G ->
  forall c p h L,environment xs a D p h L c -> scoped_code g h c=true -> placed xs p (proof_node c) ->
  records_rank xs D a p=events (rank_expression (classifier (plan_code c h L G))).
Proof.
  intros F R E Glob;induction c;intros p h L Env V X;unfold records_rank at 1;
    rewrite (located_end _ _ _ X);replace (p+nodes _-p) with (nodes (proof_node ltac:(match type of X with placed _ _ (proof_node ?c)=>exact c end))) by lia.
  all: try (rewrite (terminal_core xs _ p _ F (proj2 (proof_form _)) X) by (try destruct name;reflexivity);
            rewrite (boundary_agreement _ _ _ _ _ _ _ _ _ R E Glob Env V X) by (try destruct name;reflexivity);
            cbn [plan_code classifier rank_expression materialize events];try reflexivity).
  - cbn [environment] in Env;destruct Env as [_ [_ [U W]]];cbn [scoped_code] in V;apply andb_true_iff in V as [V Z].
    assert (A:placed xs (child xs p 0) (proof_node c1)) by (eapply (located_child _ _ _ _ _ X);reflexivity).
    assert (B:placed xs (child xs p 1) (proof_node c2)) by (eapply (located_child _ _ _ _ _ X);reflexivity).
    specialize (IHc1 _ _ _ U V A);specialize (IHc2 _ _ _ W Z B);unfold records_rank in IHc1,IHc2.
    rewrite (located_end _ _ _ A) in IHc1;rewrite (located_end _ _ _ B) in IHc2.
    replace (child xs p 0+nodes (proof_node c1)-child xs p 0) with (nodes (proof_node c1)) in IHc1 by lia;
    replace (child xs p 1+nodes (proof_node c2)-child xs p 1) with (nodes (proof_node c2)) in IHc2 by lia.
    cbn [plan_code classifier rank_expression events proof_node];rewrite erased_plan.
    rewrite (product_core _ _ _ _ _ F (proj2 (proof_form (product_code c1 c2))) X).
    assert (K: child xs p 1=S p+nodes (proof_node c1)) by (apply (located_end _ _ _ A)).
    rewrite K in IHc2;exact (f_equal2 (fun u v=>down::u++up::v) IHc1 IHc2).
  - destruct (G id) as [r|j|k|o A B];try destruct o;reflexivity.
Qed.
Theorem descriptor_agreement xs D a p g h L G c :
  framed_region xs -> reads_raw xs a -> reads_proofs xs a -> holds_global xs D g G ->
  environment xs a D p h L c -> scoped_code g h c=true -> placed xs p (proof_node c) ->
  direct_agreement xs D a (read_rank xs D a) p h L G c.
Proof.
  intros F R E U Env V X;assert (K:levels RAMAncestors.binding xs p=h /\ holds_local a D p h L c) by (destruct c;cbn [environment] in Env;tauto).
  apply (borrowed_at _ _ _ _ _ g);try tauto;auto. intros x y ->;unfold returns_rank,read_rank.
  rewrite (rank_input _ _ _ _ _ F R E U _ _ _ _ Env V X),root_rank.
  destruct (rank_value (rank_expression (classifier _)));cbn [ranked];now rewrite ?Nat.add_0_r.
Qed.
