From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals FileCosts CompactMachine ParallelJudgments
  PRAMScan PRAMNames PRAMTables PRAMClosed PRAMClassifier PRAMBatch.
Import ListNotations.

Fixpoint statements_in f :=
  match f with empty_lib=>[] | next_entry prev _ T=>statements_in prev++[T] end.

Definition record_at offset t :=
  match t with node prod_tag dom body=>Some (Fields dom body (S offset) (S offset+size dom))
  | _=>None end.
Fixpoint catalog_at offset ts :=
  match ts with []=>[] | t::rest=>record_at offset t::catalog_at (offset+size t) rest end.
Definition word_total ts := fold_right (fun t n=>size t+n) 0 ts.
Definition table_rows ts := flat_map (annotated 0) ts.
Definition table_ends ts := flat_map sizes ts.

Lemma catalog_count o ts : length (catalog_at o ts)=length ts.
Proof. revert o; induction ts; intros; simpl; auto. Qed.
Lemma row_words ts : length (table_rows ts)=word_total ts /\ length (table_ends ts)=word_total ts.
Proof.
  induction ts; [split;reflexivity|]; cbn [word_total table_rows table_ends flat_map fold_right] in *;
    rewrite !length_app,annotated_size,sizes_length; unfold table_rows,table_ends,word_total in IHts; lia.
Qed.
Lemma body_catalog_bound ts : forall o,
  body_mass (catalog_at o ts)<=length ts+word_total ts /\ domain_mass (catalog_at o ts)<=word_total ts.
Proof.
  induction ts as [|t ts IH]; intros o; [simpl;lia|].
  specialize (IH (o+size t)); unfold body_mass, domain_mass, word_total in IH |- *; destruct t as [r|g|idx|op a b]; try destruct op;
    cbn [catalog_at record_at body_mass domain_mass dom_size body_size domain codomain word_total fold_right length size] in *; lia.
Qed.

Lemma catalog_placement ts pre post front back :
  length front=length pre -> Forall (closed 0) ts ->
  layout (pre++table_rows ts++post) (front++table_ends ts++back) (catalog_at (length pre) ts).
Proof.
  revert pre front; induction ts as [|t ts IH]; intros pre front L C f I; [contradiction|].
  inversion C as [|? ? Closed Rest]; subst; cbn [catalog_at] in I; destruct I as [E|I].
  - destruct t as [r|g|idx|op a b]; try destruct op; try discriminate; injection E as <-.
    split; [|exact (proj1 Closed)].
    exists (pre++[(binary_token prod_tag,0)]), (annotated 1 b++table_rows ts++post),
      (front++[size (node prod_tag a b)]), (sizes b++table_ends ts++back),0.
    cbn [domain_start domain]; rewrite !length_app; cbn [length]; repeat split; try lia.
    + unfold table_rows at 1; cbn [flat_map annotated under]; fold (table_rows ts); rewrite <- !app_assoc; cbn [List.app]; now rewrite <- !app_assoc.
    + unfold table_ends at 1; cbn [flat_map sizes]; fold (table_ends ts); rewrite <- !app_assoc; cbn [List.app]; now rewrite <- !app_assoc.
  - specialize (IH (pre++annotated 0 t) (front++sizes t) ltac:(rewrite !length_app,sizes_length,annotated_size;lia) Rest f).
    rewrite length_app,annotated_size in IH; specialize (IH I).
    cbn [table_rows table_ends flat_map]; unfold table_rows,table_ends in IH; now rewrite !app_assoc in *.
Qed.

Lemma catalog_body_placement ts pre post f :
  In (Some f) (catalog_at (length pre) ts) ->
  exists left right, pre++table_rows ts++post=left++annotated 1 (codomain f)++right /\
    length left=body_start f.
Proof.
  revert pre; induction ts as [|t ts IH]; intros pre I; [contradiction|].
  cbn [catalog_at] in I; destruct I as [E|I].
  - destruct t as [r|g|idx|op a b]; try destruct op; try discriminate; injection E as <-.
    exists (pre++(binary_token prod_tag,0)::annotated 0 a),(table_rows ts++post).
    cbn [codomain body_start]; split.
    + cbn [table_rows flat_map annotated under]; rewrite <- !app_assoc; cbn [List.app]; now rewrite <- !app_assoc.
    + rewrite length_app; cbn [length];rewrite annotated_size;lia.
  - specialize (IH (pre++annotated 0 t)); rewrite length_app,annotated_size in IH.
    destruct (IH I) as (left&right&E&L); exists left,right; split; auto.
    cbn [table_rows flat_map]; unfold table_rows in E; now rewrite !app_assoc in *.
Qed.

Lemma word_total_app xs ys : word_total (xs++ys)=word_total xs+word_total ys.
Proof. induction xs; simpl; lia. Qed.

Fixpoint nested_code c :=
  match c with
  | occurrence _|sort_code _=>[]
  | product_code a b|lambda_code a _ b|application_code _ _ a b|cast_code a b _ _ => nested_code a++nested_code b
  | use_code j a=>match a with use_code i _=>(i,j)::nested_code a | _=>nested_code a end end.
Fixpoint nested_file f :=
  match f with empty_lib=>[]|next_entry prev c _=>nested_file prev++nested_code c end.

Lemma nested_code_count c : length (nested_code c)<=length_code c.
Proof.
  induction c as [x|k|a I b J|a I T b J|A B a I b J|a I b J l r|i a I];
    cbn [length_code nested_code length]; rewrite ?length_app; try lia.
  destruct a; cbn [length]; lia.
Qed.

Lemma file_counts f :
  length (statements_in f)+word_total (statements_in f)<=words f /\ length (nested_file f)<=words f.
Proof.
  induction f; cbn [words statements_in nested_file]; [simpl;lia|].
  rewrite !length_app,word_total_app; pose proof (nested_code_count proof); cbn [word_total fold_right length]; lia.
Qed.

Theorem compact_schedule_size f w top extra extra_ends :
  let ts:=statements_in f in let rows:=table_rows ts++extra in let ends:=table_ends ts++extra_ends in
  let fs:=catalog_at 0 ts in let n:=words f in let h:=S (Nat.sqrt n) in
  Forall (closed 0) ts -> PRAMNames.fits w (section_text rows) -> Forall (fun x=>snd x<top) rows ->
  let traces:=batch_traces w top rows ends fs h (nested_file f) in
  Forall (Forall PRAMProgram.legal_stage) traces /\
  PRAMJobs.fleet_work traces<=3*((n+1)*(h+1)*(1150*(scan_depth (n+1)+1))) /\
  PRAMJobs.fleet_span traces<=1150*(scan_depth (n+1)+1).
Proof.
  intros ts rows ends fs n h C F D tr; unfold tr,h; apply compact_pair_batch; auto.
  - apply (catalog_placement ts [] extra [] extra_ends eq_refl C).
  - destruct (body_catalog_bound ts 0); destruct (file_counts f); unfold fs,n,ts in *;lia.
  - destruct (body_catalog_bound ts 0); destruct (file_counts f); unfold fs,n,ts in *;lia.
  - apply file_counts.
Qed.

Lemma statements_count f : length (statements_in f)=ParallelJudgments.entries f.
Proof. induction f;cbn [statements_in ParallelJudgments.entries];rewrite ?length_app,?IHf;cbn;lia. Qed.
Lemma historical_statement f i : nth_error (statements_in f) i=Some (ParallelJudgments.declarations f i) <-> i<ParallelJudgments.entries f.
Proof. induction f;[cbn;destruct i;intuition (lia||discriminate)|].
  cbn [statements_in ParallelJudgments.entries ParallelJudgments.declarations];unfold CompactMachine.store;
  destruct (Nat.eqb_spec i (ParallelJudgments.entries f)) as [->|N].
  - rewrite nth_error_app2,statements_count by (rewrite statements_count;lia);rewrite Nat.sub_diag;split;auto.
  - destruct (Nat.lt_ge_cases i (ParallelJudgments.entries f)) as [L|G].
    + rewrite nth_error_app1 by (rewrite statements_count;lia);rewrite IHf;lia.
    + assert (E:nth_error (statements_in f++[statement]) i=None) by
        (apply nth_error_None;rewrite length_app,statements_count;cbn;lia);rewrite E;intuition (lia||discriminate).
Qed.
Lemma catalog_lookup ts : forall i t o,nth_error ts i=Some t ->
  nth_error (catalog_at o ts) i=Some (record_at (o+word_total (firstn i ts)) t).
Proof. induction ts as [|u ts IH];intros [|i] t o E;try discriminate.
  - injection E as <-;cbn [firstn word_total fold_right catalog_at nth_error];now rewrite Nat.add_0_r.
  - cbn [catalog_at nth_error firstn word_total fold_right];specialize (IH i t (o+size u) E);
    unfold word_total in IH; now rewrite Nat.add_assoc.
Qed.
Lemma catalog_field f i : i<ParallelJudgments.entries f ->
  let ts:=statements_in f in nth_error (catalog_at 0 ts) i=Some (record_at (word_total (firstn i ts)) (ParallelJudgments.declarations f i)).
Proof. intros I ts;apply catalog_lookup with (o:=0);now apply historical_statement. Qed.
