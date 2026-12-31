From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing Intervals ClosedTarget Streaming BlockNames CompactViews CompactMachine MarkedCursor
 ParallelJudgments RecordRequests RecordDecision PRAMScan PRAMNames PRAMProgram PRAMTables PRAMClassifier PRAMClosed PRAMClassifyProgram
 PRAMInlineProgram PRAMState PRAMPathPair PRAMPaths PRAMLiteral PRAMHeads PRAMOperands PRAMApply PRAMResult PRAMUse PRAMBatch.
Import ListNotations.

Record arena:=Arena { rows:list cell; ends:list nat; ptr:base->nat; count:base->nat;
                     word_bits:nat; high:nat; catalog_rows:catalog }.
Definition text d:=section_text (rows d).
Definition site_at xs k :=match tag_at xs k,tag_at xs (child xs k 0) with
  | Some (eUse j),Some (eUse i)=>(i,j) | _,_=>(0,0) end.
Definition physical_sites xs:=map (site_at xs) (seq 0 (length xs)).
Lemma site_number xs k : k<length xs->nth_error (physical_sites xs) k=Some (site_at xs k).
Proof. intro I;unfold physical_sites;rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) I);reflexivity. Qed.
Definition cache d xs h:=batch_traces (word_bits d) (high d) (rows d) (ends d) (catalog_rows d) h (physical_sites xs).
Definition chosen d xs h owner:=gather owner (completed (selector_stage (catalog_rows d) (physical_sites xs) h)) (cache d xs h).
Definition nested_job d xs h owner a:=let g:=chosen d xs h owner in
  let q:=result_stage (word_bits d) (text d) (completed g) (ptr d a) (count d a) in series [g;q].
Definition computed_row d b target:=classify_stages (word_bits d) (high d) (rows d) (ends d) (ptr d target) (count d target) 0
  (base_cells (rows d) (ptr d) (count d) 0 b).
Definition computed_job d b a target:=let tr:=computed_row d b target in
  let q:=result_stage (word_bits d) (text d) (receipt tr) (ptr d a) (count d a) in series (tr++[q]).
Definition literal_job d f t:=joined (literal_jobs (word_bits d) (text d) (ptr d t) (count d t) (fragments (ptr d) (count d) f)).
Definition inline d v f:=series (inline_row (rows d) (ptr d) (count d) v f).
Definition simple x:=series [scalar (Nat.b2n x)].
Definition compare_head d ranks v f:=match v with component_rank p=>rank_task (text d) (ptr d) ranks p f|_=>inline d v f end.
Definition compare_shared d ranks xs h owner p v t:=match v with
  | missing=>simple false |RecordRequests.literal f=>literal_job d f t
  | weakened k x=>literal_job d (single x) t
  | component_rank r=>rank_task (text d) (ptr d) ranks r (single t)
  | applied b a=>match tag_at xs p with Some (eUse _)=>nested_job d xs h owner a|_=>computed_job d b a t end end.
Definition compare_type d ranks xs h owner p v origin f:=match origin,f with
  |statement_field _,single t=>compare_shared d ranks xs h owner p v t
  |_,_=>compare_head d ranks v f end.
Definition dispatch xs D d a ranks h owner request :=let v:=RecordRequests.source xs D in match request with
  | impossible=>simple false
  | sort_test p=>sort_task (text d) (ptr d) ranks (v p)
  | equality src target=>match target with known_rank _=>inline d (RecordRequests.literal (single src)) (single target)
     | _=>literal_job d (single src) target end
  | path_test l r=>joined (pair_jobs (word_bits d) (paths a l) (paths a r) [] [])
  | type_test p o f=>compare_type d ranks xs h owner p (v p) o f end.

Definition width_ok d:=PRAMNames.fits (word_bits d) (text d) /\ Forall (fun c=>snd c<high d) (rows d).
Definition indexed_target d t T:=exists pre post front back ambient,
  ptr d t=length pre /\count d t=size T /\ length front=length pre /\
  rows d=pre++annotated ambient T++post /\ ends d=front++sizes T++back.
Definition cached_at xs d owner i j b t:=owner<length xs /\site_at xs owner=(i,j) /\
  exists x y,nth_error (catalog_rows d) i=Some (Some x) /\nth_error (catalog_rows d) j=Some (Some y) /\
  codomain x=b /\domain y=t.
Definition shared_inputs xs d a owner p v j t:=
  let T:=fetch a t in placed (text d) (ptr d t) T /\count d t=size T /\ closed 0 T /\
  match v with applied b arg=>
    placed (text d) (ptr d arg) (fetch a arg) /\ count d arg=size (fetch a arg) /\
    match tag_at xs p with Some (eUse i)=>cached_at xs d owner i j (fetch a b) T|_=>indexed_target d t T end
  | _=>True end.
Definition request_inputs xs D d a owner req:=match req with
  | path_test l r=>PRAMNames.fits (word_bits d) (pair_text (paths a l) (paths a r) [] [])
  | type_test p (statement_field j) (single t)=>shared_inputs xs d a owner p (RecordRequests.source xs D p) j t
  |_=>True end.
Lemma annotations t k : annotate k t=annotated k t.
Proof. revert k;induction t;intro d;cbn [annotate annotated];rewrite ?IHt1,?IHt2;reflexivity. Qed.
Lemma computed_job_result d a b arg t : width_ok d ->storage (rows d) (ptr d) (count d) a->
  indexed_target d t (fetch a t) ->closed 0 (fetch a t) ->
  placed (text d) (ptr d arg) (fetch a arg) ->count d arg=size (fetch a arg) ->
  let j:=computed_job d b arg t in let n:=size (fetch a b) in
  realizes j (demand_value (Some (beta (fetch a b) (fetch a arg))) (fetch a t)) /\
  meter j<=1150*(n+1)*(scan_depth n+1)+100+5*scan_depth (length (text d)) /\
  depth j<=1150*(scan_depth n+1)+100+5*scan_depth (length (text d)).
Proof.
  intros [F W] S (pre&post&front&back&ambient&P&N&L&R&E) C [AB AT] Arg j n.
  pose proof (shared_demand_run (word_bits d) (high d) pre post front back ambient (fetch a t) 0 (fetch a b) (fetch a arg) (ptr d arg)) as Q.
  rewrite <-R,<-E,<-P in Q;fold (text d) in Q;destruct (Q (eq_trans L (eq_sym P)) F W C AB AT) as [Legal [BW [BS Exact]]].
  assert (Tr:computed_row d b t=classify_stages (word_bits d) (high d) (rows d) (ends d) (ptr d t) (size (fetch a t)) 0 (annotated 0 (fetch a b))) by
    (unfold computed_row;rewrite N,(read_cells _ _ _ a S),annotations;reflexivity).
  fold n in BW,BS;rewrite <-Tr in Legal,BW,BS,Exact;unfold j,computed_job;rewrite Arg;split;[|split;assumption].
  split;[exact Legal|];unfold completed_task,job_port;rewrite last_append_one;unfold receipt;rewrite Exact;cbn [demand_value];rewrite compare_view_exact;reflexivity.
Qed.

Lemma nested_job_result xs d a h owner i j b t arg : width_ok d ->layout (rows d) (ends d) (catalog_rows d) ->
  cached_at xs d owner i j b t -> placed (text d) (ptr d arg) (fetch a arg) ->count d arg=size (fetch a arg) ->
  let task:=nested_job d xs h owner arg in realizes task (demand_value (Some (beta b (fetch a arg))) t) /\
  meter task<=170+5*scan_depth (length (text d)) /\depth task<=125+5*scan_depth (length (text d)).
Proof.
  intros [F W] L (O&I&x&y&X&Y&<-&<-) [AB AT] Arg task;pose proof (site_number xs owner O) as K;rewrite I in K.
  destruct (nested_use_result _ _ _ _ _ h _ owner i j x y (fetch a arg) (ptr d arg) L F W X Y K AB AT) as [G [BW [BS Exact]]].
  set (g:=chosen d xs h owner);fold g in G,BW,BS,Exact;unfold task,nested_job;rewrite Arg;fold g.
  assert (Len:length (text d)=length (rows d)) by (unfold text,section_text;apply length_map).
  split;[|split;rewrite Len;assumption]. split;[exact G|];change (completed (result_stage (word_bits d) (text d) (completed g) (ptr d arg) (size (fetch a arg))) 0=1 <-> demand_value (Some (beta (codomain x) (fetch a arg))) (domain y)=true).
  change (completed (result_stage (word_bits d) (text d) (completed g) (ptr d arg) (size (fetch a arg))) 0=1 <-> substitute 0 (fetch a arg) (codomain x)=domain y) in Exact;rewrite Exact;cbn [demand_value];rewrite compare_view_exact;reflexivity.
Qed.
Definition charge xs D a req :=match req with
  |type_test p (statement_field _) (single _) =>match RecordRequests.source xs D p with applied b _=>
    match tag_at xs p with Some (eUse _)=>1|_=>S (size (fetch a b)) end|_=>1 end
  |type_test _ _ f=>S (size (value a f))
  |path_test l r=>2+path_cost (paths a l)+path_cost (paths a r)
  |_=>1 end.
Definition meets j bit k n:=realizes j bit /\ meter j<=1500*k*(scan_depth (n+1)+1) /\depth j<=1500*(scan_depth (n+1)+1).
Lemma estimate j b k n work_bound span_bound : realizes j b ->meter j<=work_bound ->depth j<=span_bound ->
  work_bound<=1500*k*(scan_depth (n+1)+1) ->span_bound<=1500*(scan_depth (n+1)+1) ->meets j b k n.
Proof. unfold meets;intros R W D X Y;split;[exact R|];split;lia. Qed.
Lemma scalar_meets b k n:0<k->meets (simple b) b k n.
Proof. intro P;destruct (scalar_task b) as [R [W D]];apply (estimate _ _ _ _ 3 3 R W D);nia. Qed.
Lemma literal_meets d a f t T n:width_ok d->storage (rows d) (ptr d) (count d) a->placed (text d) (ptr d t) T ->count d t=size T ->
  length (text d)<=n->meets (literal_job d f t) (demand_value (Some (plain (value a f))) T) 1 n.
Proof.
  intros [F D] S OT Count N;destruct (formula_demand _ _ _ _ _ f _ T F (plain_layout _ _ _ _ S) OT) as [L [M [W [R E]]]].
  unfold literal_job;rewrite Count;apply (estimate _ _ _ _ (1000+15*scan_depth (length (text d))) (400+5*scan_depth (length (text d))));
   [split;[split;assumption|exact E]|exact W|exact R| | ];pose proof (scan_depth_mono (length (text d)) (n+1) ltac:(lia));lia.
Qed.
Lemma compare_head_meets d a ranks v f n:
  storage (rows d) (ptr d) (count d) a ->S(size (value a f))<=n ->
  meets (compare_head d ranks v f) (demand_value (contents a ranks v) (value a f)) (S(size (value a f))) n.
Proof.
  intros S N;pose proof (scan_depth_mono (size (value a f)) (n+1) ltac:(lia)) as K.
  destruct v as [|x|k x|b arg|p];cbn [compare_head].
  all:try match goal with |-meets (inline _ ?v _) _ _ _=>destruct (inline_record_request _ _ _ a ranks v f S ltac:(discriminate)) as [E [W D]];
       eapply estimate;[exact E|exact W|exact D|nia|lia] end.
  destruct (rank_task_correct _ _ _ a ranks p f (plain_layout _ _ _ _ S)) as [E [W D]];
    eapply estimate;[exact E|exact W|exact D|nia|lia].
Qed.
Lemma shared_meets xs D d a ranks h owner p j t n : width_ok d ->storage (rows d) (ptr d) (count d) a->
  layout (rows d) (ends d) (catalog_rows d) ->length (text d)<=n ->
  shared_inputs xs d a owner p (RecordRequests.source xs D p) j t ->charge xs D a (type_test p (statement_field j) (single t))<=n ->
  let s:=RecordRequests.source xs D p in meets (compare_shared d ranks xs h owner p s t)
    (demand_value (contents a ranks s) (fetch a t)) (charge xs D a (type_test p (statement_field j) (single t))) n.
Proof.
  intros W S G N Params C v;unfold v,charge in *;unfold shared_inputs in Params;destruct Params as [P [Count [Z U]]].
  destruct (RecordRequests.source xs D p) as [|f|k x|b arg|r];cbn [compare_shared value contents].
  - apply scalar_meets;lia.
  - apply literal_meets;assumption.
  - destruct W as [F DW];destruct (weakened_demand _ _ _ _ a x k _ (fetch a t) F (plain_layout _ _ _ _ S) P Z) as [L [M [BW [BS E]]]].
    unfold literal_job;rewrite Count;eapply estimate;[split;[split;assumption|exact E]|exact BW|exact BS| | ];
      pose proof (scan_depth_mono (length (text d)) (n+1) ltac:(lia));lia.
  - destruct U as [Arg [AC B]];pose proof (scan_depth_mono (length (text d)) (n+1) ltac:(lia)) as DT.
    destruct (tag_at xs p) as [o|];[destruct o|]. all:try solve [destruct (computed_job_result d a b arg t W S B Z Arg AC) as [E [BW BS]];
      pose proof (scan_depth_mono (size (fetch a b)) (n+1) ltac:(lia)) as DB;
      eapply estimate;[exact E|exact BW|exact BS|nia|lia]].
    destruct (nested_job_result xs d a h owner name j (fetch a b) (fetch a t) arg W G B Arg AC) as [E [BW BS]];
      eapply estimate;[exact E|exact BW|exact BS|lia|lia].
  - destruct (rank_task_correct _ _ _ a ranks r (single t) (plain_layout _ _ _ _ S)) as [E [BW BS]];
      eapply estimate;[exact E|exact BW|exact BS|nia|lia].
Qed.

Theorem record_request_pram xs D d a ranks h owner r n : width_ok d ->storage (rows d) (ptr d) (count d) a->
  layout (rows d) (ends d) (catalog_rows d) ->length (text d)<=n->
  request_inputs xs D d a owner r ->charge xs D a r<=n ->
  meets (dispatch xs D d a ranks h owner r) (test xs D a ranks r) (charge xs D a r) n.
Proof.
  intros W S G N Params C;destruct r as [p|p o f|u v|l r|]; cbn [dispatch test request_inputs] in *.
  - destruct (sort_task_correct _ _ _ a ranks (RecordRequests.source xs D p) (plain_layout _ _ _ _ S)) as [E [BW BS]].
    unfold charge;eapply estimate;[exact E|exact BW|exact BS|nia|lia].
  - destruct o as [|j];[apply compare_head_meets;assumption|];destruct f as [t|u v].
    + exact (shared_meets xs D d a ranks h owner p j t n W S G N Params C).
    + apply compare_head_meets;assumption.
  - destruct v as [p|p|k].
    1:exact (literal_meets d a (single u) (raw_at p) _ n W S (resident_placed _ _ _ (proj1 (S (raw_at p)))) (proj2 (S (raw_at p))) N).
    1:exact (literal_meets d a (single u) (erased_at p) _ n W S (resident_placed _ _ _ (proj1 (S (erased_at p)))) (proj2 (S (erased_at p))) N).
    destruct (inline_record_request _ _ _ a ranks (RecordRequests.literal (single u)) (single (known_rank k)) S ltac:(discriminate)) as [E [BW BS]].
    eapply estimate;[exact E|exact BW|exact BS| |];change (size (value a (single (known_rank k)))) with 1;change (scan_depth 1) with 1;cbn [charge];nia.
  - set (a1:=paths a l);set (a2:=paths a r);fold a1 a2 in C,Params.
    destruct (path_pair_pram (word_bits d) a1 a2 [] [] Params) as [L [M [BW [BS E]]]].
    cbn [charge] in *;fold a1 a2 in C|-*;set (k:=path_cost a1+path_cost a2) in BW,BS.
    eapply estimate;[split;[split;assumption|unfold completed_task;rewrite E;destruct (out _);intuition discriminate]|exact BW|exact BS| |];
      pose proof (scan_depth_mono (k+1) (n+1) ltac:(unfold k;lia));unfold k in *;nia.
  - apply scalar_meets;cbn [charge];lia.
Qed.
