From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMAncestors RAMParents
  ClosedTarget Intervals FileCosts CompactViews CompactMachine CompactScope CompactRecords MarkedCursor BlockNames RecordRequests
  RawIntervals Streaming PRAMScan PRAMNames PRAMProgram PRAMTables PRAMClassifier PRAMClosed PRAMMarkIndex PRAMMarkProgram PRAMInlineProgram
  PRAMJobs PRAMBatch PRAMState PRAMPaths PRAMPathPair PRAMLiteral PRAMOperands PRAMResult PRAMDispatch PRAMFleet OperandArena.
Import ListNotations.

(** A step's first child is the new raw term. Its parent's first child
    is the immediately preceding raw term, including at the first step.
    The terminal [done] borrows the last term by exactly the same rule. *)
Definition preceding xs i:=S (parents xs i).
Definition terminal xs i:=preceding xs (RAMFrameLanes.ends xs i-1).
Definition kind_word t:=match t with binary_token app_tag=>1|binary_token lam_tag=>2|_=>0 end.
Definition word_arrow xs d i j k :=
  let n:=span_at xs i in let m:=span_at xs j in
  arrow_stages (word_bits d) (text d) i j n m (rebased (rows d) i n 0)
     (map kind_word (slice (text d) i n)) (segment (span_at xs) i n) k.
Definition route xs d i:=match tag_at xs i with Some (step k)=>word_arrow xs d (preceding xs i) (S i) k
  |_=>[scalar 1] end.
Definition finish xs d p q:=let i:=terminal xs p in let j:=terminal xs q in
  [PRAMPathPair.literal_job (word_bits d) (text d) i j (span_at xs i) (span_at xs j)].
Definition runs xs d p q:=map (route xs d) (seq p (span_at xs p)++seq q (span_at xs q))++[finish xs d p q].

Definition raw_layout xs d t p:=
  PRAMOperands.resident (rows d) p t /\ segment (span_at xs) p (size t)=PRAMClassifier.sizes t /\ span_at xs p=size t.
Lemma raw_layout_at xs ec es ep el w top cat :
 framed_region xs->forall t p,RAMPlacement.placed xs p (raw_node t)->
 raw_layout xs (arena_for xs ec es ep el w top cat) t p.
Proof.
  intros F t p P;destruct (raw_placement _ F _ _ P) as [A B].
  pose proof (located_end _ _ _ P) as E;rewrite raw_length in E;assert (K:span_at xs p=size t) by (unfold span_at;lia).
  split;[|auto];apply resident_left.
  pose proof (located_size _ _ _ P) as L;rewrite raw_length in L;exists (RAMScopeFields.current_h xs p);
  split;[rewrite prefix_size;lia|]. unfold raw_cells;change (map (RawIntervals.cell xs) (seq 0 (length xs))) with (segment (RawIntervals.cell xs) 0 (length xs)).
  rewrite (full_segment _ _ _ _ [(rank_token 0,0)] L).
  set (pre:=segment (RawIntervals.cell xs) 0 p);set (mid:=segment (RawIntervals.cell xs) p (size t)) in *.
  assert (Len:length pre=p) by (unfold pre,segment;now rewrite length_map,length_seq).
  assert (Wid:length mid=size t) by (unfold mid,segment;now rewrite length_map,length_seq).
  match goal with |-slice (_++_++?post) _ _=_=>pose proof (offset_slice pre mid post) as Slice end.
  rewrite Len,Wid in Slice;now rewrite Slice.
Qed.
Lemma node_kinds t:map kind_word (Intervals.prefix t)=kinds t /\PRAMClassifier.sizes t=lengths t.
Proof. unfold kinds,lengths;induction t;try destruct o;cbn [Intervals.prefix PRAMMarkIndex.nodes map sizes kind_word kind] in *;rewrite ?map_app;intuition congruence. Qed.
Lemma normalized t :annotate 0 t=annotated 0 t.
Proof. apply annotations. Qed.
Lemma arrow_reads xs d i j s t k:
 raw_layout xs d s i->raw_layout xs d t j->
 word_arrow xs d i j k=arc_trace (word_bits d) (text d) (Arrow s t i j k).
Proof.
  intros [R [N S]] [U [M T]];pose proof (resident_placed _ _ _ R) as [_ P].
  fold (text d) in P;unfold word_arrow,arc_trace;rewrite S,T,(rebase_resident _ _ _ 0 R),normalized,P,N,(proj1 (node_kinds s)),(proj2 (node_kinds s));reflexivity.
Qed.

Definition idle p n:=map (fun _=>@None arrow) (seq p n).
Fixpoint expected s i (ys:list (nat*tree)) p :=
 match ys with []=>[None]|(k,t)::rest=>Some (Arrow s t i (S p) k)::idle (S p) (size t)++
     expected t (S p) rest (S p+size t) end.
Definition trail_slots (l:prepared_path) p:=
 None::idle (S p) (size (fst l))++expected (fst l) (S p) (snd l) (S p+size (fst l)).
Definition worker d (a:option arrow):=match a with Some a=>arc_trace (word_bits d) (text d) a|None=>[scalar 1] end.
Lemma quiet xs d t:forall p,RAMPlacement.placed xs p (raw_node t)->
 map (route xs d) (seq p (size t))=map (worker d) (idle p (size t)).
Proof.
  induction t;intros p P;pose proof (known_tag _ _ _ P) as Tag;
   try solve [cbn [size seq map idle];unfold route;rewrite Tag;reflexivity].
  pose proof (children_placed _ _ _ P) as [L [R _]];rewrite raw_length in R;specialize (IHt1 _ L);specialize (IHt2 _ R).
  cbn [size seq map idle];rewrite seq_app,!map_app;cbn [idle] in IHt1,IHt2.
  rewrite IHt1,IHt2;unfold route at 1;rewrite Tag;now destruct o.
Qed.
Lemma step_parent xs p x a b:framed_region xs->shape (binary x a b)->RAMPlacement.placed xs p (binary x a b)->
 parents xs (S p+CompactRecords.nodes a)=p.
Proof. intros F S P;apply (direct _ _ _ _ F S P);cbn [children_of starts In];auto. Qed.
Lemma arrow_layout xs d :framed_region xs ->
 (forall t p,RAMPlacement.placed xs p (raw_node t)->raw_layout xs d t p)->
 forall ys p i s,RAMPlacement.placed xs p (arrows_node ys)->preceding xs p=i ->
 RAMPlacement.placed xs i (raw_node s)->
 map (route xs d) (seq p (CompactRecords.nodes (arrows_node ys)))=map (worker d) (expected s i ys p) /\
 RAMPlacement.placed xs (preceding xs (p+CompactRecords.nodes (arrows_node ys)-1)) (raw_node (endpoint s ys)).
Proof.
  intros F Layout ys;induction ys as [|[k t] ys IH];intros p i s P Prev Start;pose proof (known_tag _ _ _ P) as Tag.
  - cbn [arrows_node CompactRecords.nodes seq map expected endpoint];unfold route;rewrite Tag;
    replace (p+1-1) with p by lia;rewrite Prev;auto.
  - pose proof (children_placed _ _ _ P) as [A [B _]];rewrite raw_length in B.
    pose proof (step_parent xs p (step k) (raw_node t) (arrows_node ys) F (proj2 (arrows_form ((k,t)::ys))) P) as Parent;
    rewrite raw_length in Parent.
    destruct (IH _ (S p) t B ltac:(unfold preceding;now rewrite Parent) A) as [L Goal].
    split.
    + cbn [arrows_node CompactRecords.nodes];rewrite raw_length;cbn [seq map expected];rewrite seq_app,!map_app,L,(quiet _ d _ _ A).
      unfold route at 1;rewrite Tag,Prev;cbn [arrows_node top];rewrite (arrow_reads xs d i (S p) s t k (Layout _ _ Start) (Layout _ _ A));reflexivity.
    + cbn [arrows_node CompactRecords.nodes endpoint];rewrite raw_length;replace (p+S (size t+CompactRecords.nodes (arrows_node ys))-1)
        with (S p+size t+CompactRecords.nodes (arrows_node ys)-1) by lia;exact Goal.
Qed.
Lemma trail_layout xs d :framed_region xs ->
 (forall t p,RAMPlacement.placed xs p (raw_node t)->raw_layout xs d t p)->
 forall l p,RAMPlacement.placed xs p (trail_node l)->
 map (route xs d) (seq p (span_at xs p))=map (worker d) (trail_slots l p) /\
 RAMPlacement.placed xs (terminal xs p) (raw_node (endpoint (fst l) (snd l))).
Proof.
  intros F L [s ys] p P;pose proof (known_tag _ _ _ P) as Tag;
    pose proof (children_placed _ _ _ P) as [A [B _]];cbn [fst snd] in *;rewrite raw_length in B.
  pose proof (step_parent xs p path (raw_node s) (arrows_node ys) F (proj2 (trail_form (s,ys))) P) as Parent;rewrite raw_length in Parent.
  destruct (arrow_layout xs d F L ys _ (S p) s B ltac:(unfold preceding;now rewrite Parent) A) as [Y End].
  pose proof (located_end _ _ _ P) as E;cbn [trail_node fst snd CompactRecords.nodes] in E;rewrite raw_length in E.
  split.
  - unfold span_at;rewrite E;replace (p+S (size s+CompactRecords.nodes (arrows_node ys))-p) with (S (size s+CompactRecords.nodes (arrows_node ys))) by lia.
    cbn [seq map trail_slots fst snd];rewrite seq_app,!map_app,(quiet _ d _ _ A),Y;unfold route at 1;rewrite Tag;reflexivity.
  - unfold terminal;rewrite E;replace (p+S (size s+CompactRecords.nodes (arrows_node ys))-1)
      with (S p+size s+CompactRecords.nodes (arrows_node ys)-1) by lia;exact End.
Qed.

Definition placed_op text a:=match a with None=>True|Some a=>PRAMPaths.placed text (source_at a) (source a)
  /\ PRAMPaths.placed text (target_at a) (target a) end.
Definition weight (a:option arrow):=match a with None=>0|Some a=>1+size (target a) end.
Definition total ops:=fold_right (fun a n=>weight a+n) 0 ops.
Definition bit (a:option arrow):=match a with None=>true|Some a=>accepts_arrow a end.
Lemma idle_batch p n : length (idle p n)=n /\ total (idle p n)=0 /\ forallb bit (idle p n)=true /\
  forall text,Forall (placed_op text) (idle p n).
Proof. revert p;induction n;intro p;[cbn;auto|].
  destruct (IHn (S p)) as [E [G [B C]]];change (S (length (idle (S p) n))=S n /\ total (idle (S p) n)=0 /\
     forallb bit (idle (S p) n)=true /\ forall text,Forall (placed_op text) (None::idle (S p) n));split;[lia|];split;auto;split;auto.
  intro text;constructor;[exact I|apply C]. Qed.
Lemma total_app xs ys :total (xs++ys)=total xs+total ys.
Proof. unfold total;induction xs;cbn [List.app fold_right];lia. Qed.
Lemma expected_facts ys :forall s i p x,length (expected s i ys p)=work_arrows ys /\
 total (expected s i ys p)+1=work_arrows ys /\
 forallb bit (expected s i ys p)=forallb accepts_arrow (edges s x ys).
Proof.
  induction ys as [|[k t] ys IH];intros s i p x;[repeat split|].
  destruct (IH t (S p) (S p+size t) (x+size s)) as [N [W B]];
    destruct (idle_batch (S p) (size t)) as [U [V [K _]]].
  cbn [expected forallb bit edges length work_arrows];rewrite forallb_app,K,B,length_app,U,N.
  split;[reflexivity|];split;[|reflexivity].
  change (1+size t+total (idle (S p) (size t)++expected t (S p) ys (S p+size t))+1=1+size t+work_arrows ys);rewrite total_app,V;lia.
Qed.
Lemma trail_facts l p :length (trail_slots l p)=S (path_cost l) /\total (trail_slots l p)<=path_cost l /\
 forallb bit (trail_slots l p)=forallb accepts_arrow (edges (fst l) 0 (snd l)).
Proof.
  destruct l as [s ys];destruct (expected_facts ys s (S p) (S p+size s) 0) as [N [W B]];
  destruct (idle_batch (S p) (size s)) as [U [V [K _]]];unfold trail_slots,path_cost;cbn [length fst snd bit forallb].
  rewrite forallb_app,K,B,length_app,U,N;split;[lia|];split;[change (total (idle (S p) (size s)++expected s (S p) ys (S p+size s))<=size s+work_arrows ys);rewrite total_app,V;lia|reflexivity].
Qed.
Lemma expected_positions xs d :
 (forall t p,RAMPlacement.placed xs p (raw_node t)->raw_layout xs d t p)->
 forall ys s i p,RAMPlacement.placed xs p (arrows_node ys)->RAMPlacement.placed xs i (raw_node s)->
 Forall (placed_op (text d)) (expected s i ys p).
Proof.
  intros L ys;induction ys as [|[k t] ys IH];intros s i p P Q;[repeat constructor|].
  pose proof (children_placed _ _ _ P) as [A [B _]];rewrite raw_length in B;cbn [expected];constructor.
  - split;apply resident_placed;apply L;assumption.
  - apply Forall_app;split;[apply (proj2 (proj2 (proj2 (idle_batch _ _))))|eapply IH;eassumption].
Qed.
Lemma trail_positions xs d l p: (forall t p,RAMPlacement.placed xs p (raw_node t)->raw_layout xs d t p)->
 RAMPlacement.placed xs p (trail_node l)->Forall (placed_op (text d)) (trail_slots l p).
Proof.
  intros L P;destruct l as [s ys];pose proof (children_placed _ _ _ P) as [A [B _]];cbn [fst snd] in A,B;rewrite raw_length in B.
  constructor;[exact I|];apply Forall_app;split;[apply (proj2 (proj2 (proj2 (idle_batch _ _))))|eapply expected_positions;eassumption].
Qed.
Lemma scalar_one:let tr:=[scalar 1] in Forall legal_stage tr /\ work tr<=3 /\span tr<=3 /\job_port tr=1.
Proof. destruct (scalar_task true) as [[L E] [W S]];cbn [Nat.b2n] in L,E,W,S;
  split;[exact L|];split;[exact W|];split;[exact S|];apply E;reflexivity. Qed.
Lemma workers d ops n:fits (word_bits d) (text d)->Forall (placed_op (text d)) ops->total ops<=n->
 let runs:=map (worker d) ops in let rate:=scan_depth n+1 in
 Forall (Forall legal_stage) runs /\fleet_work runs<=(1000*total ops+3*length ops)*rate /\
 fleet_span runs<=1000*rate /\ forall x,In x ops->job_port (worker d x)=Nat.b2n (bit x).
Proof.
  intros F Places N tr r.
  assert (Member:forall a,In a ops->weight a<=total ops) by (apply PRAMFleet.sum_member).
  assert (K:forall a, In a ops->let j:=worker d a in Forall legal_stage j /\
    work j<=(1000*weight a+3)*r /\span j<=1000*r /\job_port j=Nat.b2n (bit a)).
  { intros [a|] I j;[|destruct scalar_one as [L [W [D E]]];cbn [weight bit Nat.b2n];unfold j,worker;split;[exact L|];split;[unfold r;lia|];split;[unfold r;lia|exact E]].
    pose proof (proj1 (Forall_forall _ _) Places _ I) as [P Q];destruct P as [SB S],Q as [TB T];
    destruct (arrow_pram (word_bits d) _ _ _ 0 _ _ (mark a) F SB TB S T) as [L [W [D _]]].
    pose proof (Member _ I) as C;change (1+size (target a)<=total ops) in C.
    pose proof (scan_depth_mono (size (target a)) n ltac:(lia)) as K.
    split;[exact L|];split;[cbn [weight];eapply Nat.le_trans;[exact W|apply Nat.mul_le_mono;[lia|unfold r;lia]]|].
    split;[eapply Nat.le_trans;[exact D|unfold r;lia]|apply arc_finished;auto;split;assumption]. }
  destruct (fleet_bounds (worker d) ops (fun a=>1000*weight a+3) r (1000*r)
    ltac:(intros a I;destruct (K _ I) as [L [B [D _]]];auto)) as [L [W D]].
  assert (E:fold_right (fun (x:option arrow) n=>1000*weight x+3+n) 0 ops=1000*total ops+3*length ops).
  { clear -ops;induction ops;[reflexivity|];change (1000*weight a+3+fold_right (fun (x:option arrow) n=>1000*weight x+3+n) 0 ops =1000*(weight a+total ops)+3*S (length ops));lia. }
  split;[exact L|];split;[now rewrite <-E|];split;[exact D|];intros;apply K;assumption.
Qed.

Theorem physical_paths xs d l r p q n:
 framed_region xs->(forall t p,RAMPlacement.placed xs p (raw_node t)->raw_layout xs d t p)->
 fits (word_bits d) (text d)->RAMPlacement.placed xs p (trail_node l)->RAMPlacement.placed xs q (trail_node r)->
 let k:=2+path_cost l+path_cost r in k<=n->
 meets (joined (runs xs d p q)) (out (path_compare l r)) k n.
Proof.
  intros F Lay W P Q k N;set (ops:=trail_slots l p++trail_slots r q);set (jobs:=runs xs d p q);set (z:=finish xs d p q).
  destruct (trail_layout xs d F Lay _ _ P) as [L A];destruct (trail_layout xs d F Lay _ _ Q) as [R B].
  assert (J:jobs=map (worker d) ops++[z]) by (unfold jobs,runs,ops,z;rewrite !map_app,L,R;reflexivity).
  assert (Plac:Forall (placed_op (text d)) ops) by (apply Forall_app;split;eapply trail_positions;eassumption).
  destruct (trail_facts l p) as [NL [WL BL]];destruct (trail_facts r q) as [NR [WR BR]].
  assert (M:total ops<=k) by (unfold ops,k;rewrite total_app;lia).
  assert (Width:length ops=k) by (unfold ops,k;rewrite length_app;lia).
  assert (Nj:length jobs=k+1) by (rewrite J,length_app,length_map,Width;reflexivity).
  destruct (workers d ops n W Plac ltac:(lia)) as [G [Cost [Depth Bits]]].
  destruct (Lay _ _ A) as [RA [_ SA]];destruct (Lay _ _ B) as [RB [_ SB]].
  pose proof (resident_placed _ _ _ RA) as U;pose proof (resident_placed _ _ _ RB) as V;fold (text d) in U,V.
  destruct (literal_port _ _ _ _ _ _ W U V) as [End [EW [ED [EZ EB]]]].
  set (test:=literal_edge (endpoint (fst l) (snd l)) (endpoint (fst r) (snd r))).
  assert (Z:Forall legal_stage z /\ work z<=35 /\span z<=35 /\job_port z=Nat.b2n test).
  { unfold z,finish;rewrite SA,SB;split;[constructor;auto|];rewrite work_cons,span_cons;change (work []) with 0;change (span []) with 0;
    split;[lia|];split;[lia|exact EB]. }
  destruct Z as [Z [ZW [ZD ZB]]].
  destruct (conjunction_run (length jobs) 0 1 2 (merge_state jobs)) as [ML [MW [MD _]]].
  assert (Pass:merge_jobs jobs=Nat.b2n (out (path_compare l r))).
  { set (f:=fun a:option (option arrow)=>match a with Some a=>worker d a|None=>z end).
    set (accept:=fun a:option (option arrow)=>match a with Some a=>bit a|None=>test end).
    set (items:=map (@Some (option arrow)) ops++[None]).
    assert (List:jobs=map f items) by (unfold items;rewrite map_app,map_map,J;reflexivity).
    rewrite List,(all_results f accept items).
    - unfold items,ops;rewrite forallb_app,all_map;cbn [forallb accept];rewrite andb_true_r;
      change (Nat.b2n (forallb bit (trail_slots l p++trail_slots r q) && test)=Nat.b2n (out (path_compare l r))).
      rewrite forallb_app,BL,BR,(paths_bit l r 0 0);unfold path_bits,test;now rewrite forallb_app.
    - intros [a|] I;unfold items in I;apply in_app_or in I as [I|I];try solve [destruct I as [E|[]];discriminate|exact ZB].
      + apply in_map_iff in I as [v [E I]];injection E as <-;apply Bits;assumption.
  }
  assert (DL:scan_depth n<=scan_depth (n+1)) by (apply scan_depth_mono;lia).
  assert (DJ:scan_depth (length jobs)<=scan_depth (n+1)) by (apply scan_depth_mono;lia).
  unfold meets;split.
  - split;[split;[rewrite J;apply Forall_app;split;auto using Forall_cons,Forall_nil|exact ML]|].
    change (merge_jobs jobs=1 <->out (path_compare l r)=true);rewrite Pass;destruct (out (path_compare l r));cbn;intuition discriminate.
  - unfold meter,depth,all_span,all_cost;fold jobs;
    rewrite J,fleet_work_app,fleet_span_app,fleet_work_cons,fleet_span_cons;change (fleet_work []) with 0;change (fleet_span []) with 0.
    rewrite <-J;split.
    + assert (PW:1000*total ops+3*length ops<=1003*k) by lia.
      pose proof (Nat.mul_le_mono _ _ (scan_depth n+1) (scan_depth (n+1)+1) PW ltac:(lia)) as C.
      assert (CA:32*(length jobs+1)<=64*k) by (unfold k in *;lia).
      pose proof (Nat.mul_le_mono _ _ (scan_depth (length jobs)+1) (scan_depth (n+1)+1) CA ltac:(lia)) as H.
      change (work (history (merge_program jobs) (merge_state jobs))<=32*(length jobs+1)*(scan_depth (length jobs)+1)) in MW.
      unfold k in N;assert (1<=k) by (unfold k;lia);nia.
    + change (span (history (merge_program jobs) (merge_state jobs))<=32*(scan_depth (length jobs)+1)) in MD;lia.
Qed.
