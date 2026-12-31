From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals Streaming BlockNames CompactViews RecordRequests PRAMScan PRAMNames
 PRAMProgram PRAMTables PRAMClassifier PRAMClosed PRAMViews PRAMInline PRAMInlineProgram PRAMBorrow
 PRAMArrows PRAMLiteral PRAMResult PRAMState PRAMPaths PRAMPathPair.
Import ListNotations.

(** An interval carries its ambient depth at its first token. The
    codomain of a virtual product has one extra binder inside the
    virtual root, independent of its position in the physical file. *)
Definition rebased rows pos n extra:=let base:=nth pos (map snd rows) 0 in
  map (fun c:cell=>(fst c,extra+(snd c-base))) (slice rows pos n).
Lemma rebased_cells t d : forall extra inner,
  map (fun c:cell=>(fst c,extra+(snd c-d))) (annotated (d+inner) t)=annotate (extra+inner) t.
Proof.
  induction t;intros x h;cbn [annotate annotated map fst snd];replace (d+h-d) with h by lia;try reflexivity.
  rewrite map_app,IHt1;replace (under o (d+h)) with (d+under o h) by (destruct o;cbn;lia);
    rewrite IHt2;replace (under o (x+h)) with (x+under o h) by (destruct o;cbn;lia);reflexivity.
Qed.
Definition resident rows p t:=exists d,p+size t<=length rows /\ slice rows p (size t)=annotated d t.
Lemma rebase_resident rows p t k:resident rows p t ->rebased rows p (size t) k=annotate k t.
Proof.
  intros [d [P E]];unfold rebased.
  assert (K:nth p (map snd rows) 0=d).
  { rewrite (PRAMNames.read_map snd rows (rank_token 0,0) p) by (pose proof (MarkedCursor.tree_positive t);lia).
    replace p with (p+0) by lia;rewrite <- (nested_read rows (rank_token 0,0) p (size t) 0) by (pose proof (MarkedCursor.tree_positive t);lia);
      rewrite E;destruct t;reflexivity. }
  rewrite K,E;pose proof (rebased_cells t d k 0) as C;now rewrite !Nat.add_0_r in C.
Qed.
Lemma resident_placed rows p t:resident rows p t ->placed (section_text rows) p t.
Proof.
  intros [d [B H]];split;[unfold section_text;rewrite length_map;assumption|].
  unfold slice,section_text in *;rewrite skipn_map,firstn_map,H,erase_annotations;reflexivity.
Qed.
Definition storage rows address count a:=forall x,match x with known_rank _=>True|_=>
  resident rows (address x) (fetch a x) /\ count x=size (fetch a x) end.
Lemma plain_layout rows addr count a : storage rows addr count a->base_layout (section_text rows) addr count a.
Proof. intros S x;specialize (S x);destruct x;try exact I;destruct S;split;auto using resident_placed. Qed.
Definition base_cells rows addr count k x:=match x with known_rank r=>[(rank_token r,k)]
  | _=>rebased rows (addr x) (count x) k end.
Definition formula_cells rows addr count k f:=let read:=base_cells rows addr count in match f with
  |single x=>read k x|virtual_product x y=>(binary_token prod_tag,k)::read k x++read (S k) y end.
Lemma read_cells rows addr count a:storage rows addr count a->forall k x,base_cells rows addr count k x=annotate k (fetch a x).
Proof. intros S k x;specialize (S x);destruct x;try reflexivity;destruct S as [R E];cbn [base_cells];rewrite E;now apply rebase_resident. Qed.
Lemma formula_exact rows addr count a:storage rows addr count a->forall k f,formula_cells rows addr count k f=annotate k (value a f).
Proof. intros S k [x|x y];cbn [formula_cells value annotate under];now rewrite !(read_cells rows addr count a S). Qed.
Definition inline_row rows addr count v target:=let T:=flat_map (words_of (section_text rows)) (fragments addr count target) in
  match v with
  | missing=>[scalar 0]
  | RecordRequests.literal f=>full_inline (formula_cells rows addr count 0 f) [(index_token 0,0)] T
  | weakened k x=>full_inline (base_cells rows addr count 0 x) [(index_token k,k)] T
  | applied b a=>full_inline (base_cells rows addr count 0 a) (base_cells rows addr count 0 b) T
  | component_rank _=>[scalar 0] end.
Lemma inline_operands rows addr count a ranks v t:
  storage rows addr count a -> (forall p,v<>component_rank p) ->
  inline_row rows addr count v t=view_stages (contents a ranks v) (value a t).
Proof.
  intros S NP;pose proof (proj2 (base_fragments (section_text rows) addr count a t (plain_layout _ _ _ _ S))) as T;
    unfold inline_row;rewrite T;destruct v;cbn [contents view_stages inputs_for];
    rewrite ?(formula_exact rows addr count a S),?(read_cells rows addr count a S);try reflexivity;exfalso;eapply NP;reflexivity.
Qed.
Theorem inline_record_request rows ptr cnt a ranks v t : storage rows ptr cnt a ->(forall p,v<>component_rank p) ->
  let j:=series (inline_row rows ptr cnt v t) in let n:=size (value a t) in
  realizes j (demand_value (contents a ranks v) (value a t)) /\meter j<=360*(n+1)*(scan_depth n+1) /\depth j<=360*(scan_depth n+1).
Proof. intros S N j n;unfold j;rewrite (inline_operands _ _ _ a ranks _ _ S N);apply inline_task. Qed.
