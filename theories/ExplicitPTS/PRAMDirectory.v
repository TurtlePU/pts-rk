From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMAncestors RAMParents
  RAMScopeFields ClosedTarget Intervals FileCosts CompactViews CompactMachine CompactScope CompactRecords ParallelJudgments
  RecordRequests FileBindings FileClass RecordContents RawIntervals OperandArena PRAMNames PRAMTables PRAMClassifier
  PRAMClosed PRAMBatch PRAMCatalog PRAMOperands PRAMDispatch PRAMFleet.
Import ListNotations.

(** The directory borrows both fields from their preorder addresses. Reading a
    row never copies its statement. The trees in [Fields] describe these two
    borrowed views and their lengths. *)
Definition row xs D j :=
  let p:=statement_pos D j in let left:=child xs p 0 in let right:=child xs p 1 in
  if is_pi xs p then Some (Fields (read_raw xs left) (read_raw xs right)
        (raw_address xs left) (raw_address xs right)) else None.
Definition directory xs D n:=map (row xs D) (seq 0 n).
Definition declared xs f:=file_indices xs (CompactScope.entries f).
Definition arena xs f ec es ep el w top:=
  arena_for xs ec es ep el w top (directory xs (declared xs f) (CompactScope.entries f)).
Lemma row_lookup xs D n j:j<n->nth_error (directory xs D n) j=Some (row xs D j).
Proof. intro J;unfold directory;rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) J);reflexivity. Qed.
Lemma global_position xs f : CompactRecords.represents xs f ->
  holds_global xs (declared xs f) (CompactScope.entries f) (ParallelJudgments.declarations f).
Proof. intro X;apply file_offsets in X;apply known_entries with (p:=0);
  [exists [];exact X|intros i I;reflexivity]. Qed.
Lemma closed_statement t : forall g h,scoped_tree g h t=true->closed h t.
Proof. induction t;intros g h H;cbn [scoped_tree scoped_name closed] in *;auto using Nat.ltb_lt.
  - now apply Nat.ltb_lt.
  - apply andb_true_iff in H as [A B];split;eauto. Qed.
Lemma scoped_statements f : scoped_file f=true->Forall (closed 0) (statements_in f).
Proof. induction f;intro F;[constructor|];cbn [scoped_file] in F;repeat rewrite andb_true_iff in F;
  cbn [statements_in];apply Forall_app;split;[apply IHf;tauto|constructor;[eapply closed_statement;apply F|constructor]]. Qed.
Lemma lexical_of_scope c :forall g h,scoped_code g h c=true->lexical_code c.
Proof. induction c;intros g h Q;cbn [lexical_code scoped_code] in *;repeat rewrite andb_true_iff in Q;
  try solve [destruct name;cbn [scoped_name] in *;intuition discriminate|tauto|intuition eauto]. Qed.
Lemma scoped_lexical f : scoped_file f=true->lexical_file f.
Proof. induction f;intros V;cbn [scoped_file lexical_file] in *;repeat rewrite andb_true_iff in V;intuition eauto using lexical_of_scope. Qed.
Lemma use_range xs f q j :CompactRecords.represents xs f->scoped_file f=true->
  tag_at xs q=Some (eUse j)->j<CompactScope.entries f.
Proof. intros X V Tag;unfold tag_at in Tag;destruct (nth_error xs q) as [[tag en]|] eqn:N;try discriminate.
  cbn in Tag;subst tag;assert (I:q<length xs) by (apply nth_error_Some;rewrite N;discriminate).
  pose proof (proj1 (file_scope_cells _ _ X (scoped_lexical _ V)) V q ltac:(lia)) as K.
  unfold live in K;rewrite N in K;cbn [local_check] in K;apply Nat.ltb_lt in K;unfold current_g in K;lia. Qed.

Lemma product_row xs D j A B :
 RAMPlacement.placed xs (statement_pos D j) (raw_node (ClosedTarget.node prod_tag A B))->
 let u:=child xs (statement_pos D j) 0 in let v:=child xs (statement_pos D j) 1 in
 RAMPlacement.placed xs u (raw_node A) /\ RAMPlacement.placed xs v (raw_node B) /\
 row xs D j=Some (Fields A B (raw_address xs u) (raw_address xs v)).
Proof. intros P u v;pose proof (located_child _ _ _ 0 (raw_node A) P eq_refl) as U;
  pose proof (located_child _ _ _ 1 (raw_node B) P eq_refl) as V.
  split;[exact U|];split;[exact V|];unfold row;rewrite (ordinary_pi _ _ _ P),(read_raw_valid _ _ _ U),(read_raw_valid _ _ _ V);reflexivity. Qed.
Lemma identifies_product xs D j t:RAMPlacement.placed xs (statement_pos D j) (raw_node t)->
 is_pi xs (statement_pos D j)=true->exists A B,t=ClosedTarget.node prod_tag A B.
Proof. intros P Y;rewrite (ordinary_pi _ _ _ P) in Y;destruct t;try destruct o;try discriminate;eauto. Qed.

Theorem directory_layout xs f ec es ep el w high:
 CompactRecords.represents xs f->scoped_file f=true->
 let d:=arena xs f ec es ep el w high in PRAMBatch.layout (rows d) (PRAMDispatch.ends d) (catalog_rows d).
Proof.
  intros X V d fld I;change (In (Some fld) (directory xs (declared xs f) (CompactScope.entries f))) in I.
  apply in_map_iff in I as [j [E J]];apply in_seq in J.
  set (D:=declared xs f) in *;pose proof (global_position _ _ X j ltac:(lia)) as G;fold D in G.
  assert (F:framed_region xs) by (apply (every_record Framing.library),framing_exact,X).
  assert (Q:is_pi xs (statement_pos D j)=true) by (unfold row in E;destruct (is_pi _ _);congruence).
  destruct (identifies_product _ _ _ _ G Q) as [A [B H]];rewrite H in G.
  destruct (product_row _ _ _ _ _ G) as [U [P R]];rewrite R in E;injection E as <-.
  split.
  - pose proof (raw_target xs ec es ep el w high (directory xs D (CompactScope.entries f)) _ _ F U) as
      (pre&post&front&back&ambient&P0&N&L&R0&E0).
    exists pre,post,front,back,ambient;repeat split;auto.
  - pose proof (proj2 (historical_statement f j) ltac:(rewrite count_eq;lia)) as J0;
    rewrite H in J0;apply nth_error_In in J0;pose proof (scoped_statements f V) as C;
    apply Forall_forall with (x:=ClosedTarget.node prod_tag A B) in C;[apply C|exact J0].
Qed.

Definition weights (f:option product_fields):=(body_size f,dom_size f).
Lemma row_weights xs D j t :RAMPlacement.placed xs (statement_pos D j) (raw_node t)->
 weights (row xs D j)=weights (record_at 0 t).
Proof. intro P;destruct t as [r|j'|k|o A B];try destruct o;
  try solve [unfold row;rewrite (ordinary_pi _ _ _ P);reflexivity].
  now rewrite (proj2 (proj2 (product_row _ _ _ _ _ P))). Qed.
Lemma mapped_weights xs f: CompactRecords.represents xs f->
 map weights (directory xs (declared xs f) (CompactScope.entries f)) =
 map (fun t=>weights (record_at 0 t)) (statements_in f).
Proof.
  intro X;apply nth_error_ext;intro j;rewrite !nth_error_map.
  destruct (Nat.lt_ge_cases j (CompactScope.entries f)) as [J|J].
  - rewrite row_lookup by exact J;pose proof (proj2 (historical_statement f j) ltac:(now rewrite count_eq)) as H;rewrite H.
    cbn [option_map];f_equal;apply row_weights,global_position;assumption.
  - assert (L:nth_error (directory xs (declared xs f) (CompactScope.entries f)) j=None)
      by (apply nth_error_None;unfold directory;now rewrite length_map,length_seq).
    assert (R:nth_error (statements_in f) j=None) by (apply nth_error_None;now rewrite statements_count,count_eq).
    now rewrite L,R.
Qed.
Lemma positioned_weights ts:forall o,map weights (catalog_at o ts)=map (fun t=>weights (record_at 0 t)) ts.
Proof. induction ts as [|t ts IH];intro o;cbn [catalog_at map];auto;rewrite IH;f_equal;destruct t;try destruct o0;reflexivity. Qed.
Lemma weighted_bills xs ys:map weights xs=map weights ys->body_mass xs=body_mass ys /\domain_mass xs=domain_mass ys.
Proof. revert ys;induction xs as [|x xs IH];intros [|y ys] H;try discriminate;[auto|].
  injection H as BW DW R;destruct (IH _ R) as [B D].
  change (1+body_size x+body_mass xs=1+body_size y+body_mass ys /\dom_size x+domain_mass xs=dom_size y+domain_mass ys);lia. Qed.
Theorem directory_budget xs f:CompactRecords.represents xs f->
 let fs:=directory xs (declared xs f) (CompactScope.entries f) in body_mass fs<=length xs /\domain_mass fs<=length xs.
Proof.
  intros X fs;pose proof (mapped_weights _ _ X) as M;rewrite <-(positioned_weights _ 0) in M;
  destruct (weighted_bills _ _ M) as [B D];unfold fs;rewrite B,D.
  destruct (body_catalog_bound (statements_in f) 0);destruct (file_counts f);pose proof (CompactRecords.file_length f).
  apply file_offsets in X;pose proof (located_size xs 0 _ (ex_intro _ [] X:RAMPlacement.placed xs 0 (library_node f)));lia. Qed.

Lemma applied_erasure xs D p b arg:RecordRequests.source xs D p=applied b arg->exists q,arg=erased_at q.
Proof. unfold RecordRequests.source;destruct (tag_at xs p) as [t|];[destruct t|];try destruct (is_pi _ _);
  try destruct (_<?_);intro H;try discriminate;inversion H;eauto. Qed.
Lemma product_domain_closed f j A B:scoped_file f=true->j<CompactScope.entries f->
  ParallelJudgments.declarations f j=ClosedTarget.node prod_tag A B->closed 0 A.
Proof. intros V J E;pose proof (proj2 (historical_statement f j) ltac:(now rewrite count_eq)) as H;
  rewrite E in H;apply nth_error_In in H;pose proof (scoped_statements _ V) as C;now apply Forall_forall with (x:=ClosedTarget.node prod_tag A B) in C;[apply C|]. Qed.

Theorem use_operands xs f ec es ep el w top er owner j:
  CompactRecords.represents xs f->scoped_file f=true->
  let D:=declared xs f in let d:=arena xs f ec es ep el w top in let a:=data_for xs er in
  storage (rows d) (ptr d) (count d) a->owner<length xs->tag_at xs owner=Some (eUse j)->
  is_pi xs (statement_pos D j)=true->
  let p:=child xs owner 0 in shared_inputs xs d a owner p (RecordRequests.source xs D p) j
      (raw_at (child xs (statement_pos D j) 0)).
Proof.
  intros X V D d a S O T Q p;pose proof (use_range _ _ _ _ X V T) as J;
  pose proof (global_position _ _ X j J) as P;fold D in P.
  destruct (identifies_product _ _ _ _ P Q) as [A [B E]];rewrite E in P.
  destruct (product_row _ _ _ _ _ P) as [U [U' R]];set (addr:=child xs (statement_pos D j) 0) in *.
  assert (F:framed_region xs) by (apply (every_record Framing.library),framing_exact,X).
  assert (VA:fetch a (raw_at addr)=A) by (apply read_raw_valid;exact U).
  pose proof (S (raw_at addr)) as SA .
  destruct SA as [Res Count];unfold shared_inputs;cbn zeta;split;[now apply resident_placed|];split;[exact Count|].
  split;[rewrite VA;eapply product_domain_closed;eassumption|].
  destruct (RecordRequests.source xs D p) as [|u|k v|b arg|q] eqn:Src;try exact I.
  destruct (applied_erasure _ _ _ _ _ Src) as [q ->];destruct (S (erased_at q)) as [Arg Len].
  split;[now apply resident_placed|];split;[exact Len|].
  pose proof (raw_target xs ec es ep el w top (directory xs D (CompactScope.entries f)) _ _ F U) as Tar.
  rewrite VA;destruct (tag_at xs p) as [tag|] eqn:Tag;[destruct tag|];try exact Tar.
  rename name into i;pose proof (use_range _ _ _ _ X V Tag) as K;unfold RecordRequests.source in Src;rewrite Tag in Src.
  destruct (is_pi xs (statement_pos D i)) eqn:Pi;try discriminate.
  injection Src as Bod ArgAddr;subst b.
  pose proof (global_position _ _ X i K) as PG;fold D in PG;destruct (identifies_product _ _ _ _ PG Pi) as [C [Body EG]];rewrite EG in PG.
  destruct (product_row _ _ _ _ _ PG) as [LC [RB Row]];unfold cached_at;split;[exact O|].
  split;[unfold site_at;rewrite T;fold p;now rewrite Tag|].
  change (catalog_rows d) with (directory xs D (CompactScope.entries f));eexists _,_;split;[rewrite row_lookup,Row by exact K;reflexivity|].
  split;[rewrite row_lookup,R by exact J;reflexivity|].
  split;[symmetry;apply read_raw_valid;exact RB|reflexivity].
Qed.

Definition path_width xs a w:=forall p,tag_at xs p=Some eCast->
 PRAMNames.fits w (PRAMPathPair.pair_text (paths a (child xs p 2)) (paths a (child xs p 3)) [] []).
Theorem directory_inputs xs f ec es ep el w top er :
 CompactRecords.represents xs f->scoped_file f=true->
 let D:=declared xs f in let d:=arena xs f ec es ep el w top in let a:=data_for xs er in
 storage (rows d) (ptr d) (count d) a->path_width xs a w->indexed_inputs xs D d a.
Proof.
  intros X V D d a S W i r I R;unfold slot in R;set (p:=i/4) in *;
  assert (O:p<length xs) by (unfold slots in I;apply in_seq in I;unfold p;apply Nat.div_lt_upper_bound;lia).
  apply nth_error_In in R;unfold at_node in R;destruct (tag_at xs p) as [tag|] eqn:T;[destruct tag|];cbn zeta in R;
    try contradiction;try solve [cbn [In] in R;repeat destruct R as [<-|R];try contradiction;exact I].
  all:try solve [cbn [In] in R;repeat destruct R as [<-|R];try contradiction;try exact Logic.I;apply W;exact T].
  destruct (is_pi xs (statement_pos D name)) eqn:Pi;cbn [In] in R;destruct R as [<-|[]];[|exact Logic.I].
  eapply (use_operands xs f ec es ep el w top er p name X V S O T Pi).
Qed.
