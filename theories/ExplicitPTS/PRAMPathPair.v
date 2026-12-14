From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals MarkedCursor CompactMachine BlockNames
  PRAMScan PRAMNames PRAMProgram PRAMTables PRAMClassifier PRAMClassifyProgram PRAMViews PRAMInlineProgram PRAMMarkProgram
  PRAMJobs PRAMBatch PRAMState PRAMPaths.
Import ListNotations.

Definition endpoint_at s xs origin := origin+length (Intervals.prefix s++tail_words xs)-size (endpoint s xs).
Lemma endpoint_pointer xs : forall s pre post,
  placed (pre++Intervals.prefix s++tail_words xs++post) (endpoint_at s xs (length pre)) (endpoint s xs).
Proof.
  induction xs as [|[p t] xs IH]; intros s pre post.
  - unfold endpoint_at;cbn [endpoint tail_words List.app];rewrite app_nil_r,prefix_length;
    replace (length pre+size s-size s) with (length pre) by lia; apply placed_here.
  - specialize (IH t (pre++Intervals.prefix s) post); unfold endpoint_at in *;
    cbn [endpoint tail_words];rewrite length_app in IH;
    rewrite length_app with (l:=Intervals.prefix s),Nat.add_assoc; now rewrite !app_assoc in *.
Qed.
Definition literal_job w text x y n m := if n=?m then query_stage w text x y n else scalar 0.
Lemma literal_port w text x y s t : PRAMNames.fits w text -> placed text x s -> placed text y t ->
  let z:=literal_job w text x y (size s) (size t) in
  legal_stage z /\ stage_work z<=35 /\ stage_span z<=35 /\ lanes z=1 /\
  completed z 0=Nat.b2n (literal_edge s t).
Proof.
  intros F [X A] [Y B] z; unfold z,literal_job,literal_edge.
  destruct (Nat.eqb_spec (size s) (size t)) as [E|N].
  - destruct (indexed_query_cost w text x y (size s) F X ltac:(lia)) as (L&W&S&V).
    split;auto;split;auto;split;auto;split;auto;rewrite barrier_exact by (auto||exact Nat.lt_0_1).
    change (Nat.b2n (same_range w text x y (size s))=Nat.b2n (if tree_eq s t then true else false)).
    apply f_equal,Bool.eq_true_iff_eq;rewrite same_range_spec by (assumption||lia);rewrite A,E,B;
      destruct (tree_eq s t);[subst;intuition|split;[intro D;apply prefix_inj in D;contradiction|discriminate]].
  - pose proof (static_bound (scalar 0) 1 3 ltac:(reflexivity) ltac:(reflexivity));
    split;[apply scalar_legal|];split;[lia|];split;[lia|];split;[reflexivity|].
    rewrite barrier_exact by (apply scalar_legal||exact Nat.lt_0_1);destruct (tree_eq s t);congruence || reflexivity.
Qed.
Definition job_port tr :=completed (last tr (scalar 0)) 0.
Definition ports (jobs:list (list stage)) i:=job_port (nth i jobs []).
Definition merge_state jobs : store:=fun _=>ports jobs.
Definition merge_program (jobs:list (list stage)):=conjunction (length jobs) 0 1 2.
Definition merge_jobs jobs:=run (merge_program jobs) (merge_state jobs) 2 0.
Lemma all_results {A} (job:A->list stage) bit (xs:list A) :
  (forall x,In x xs -> job_port (job x)=Nat.b2n (bit x)) ->
  merge_jobs (map job xs)=Nat.b2n (forallb bit xs).
Proof.
  intro Q;set (jobs:=map job xs);pose proof (conjunction_run (length jobs) 0 1 2 (merge_state jobs)) as [_ [_ [_ [E V]]]].
  change (merge_jobs jobs=1 <-> forall i,i<length jobs->ports jobs i<>0) in E.
  change (merge_jobs jobs=0 \/ merge_jobs jobs=1) in V.
  assert (F:forallb bit xs=true <-> forall i,i<length jobs->ports jobs i<>0).
  { rewrite forallb_forall;split.
    - intros B i I;unfold jobs in I;rewrite length_map in I.
      destruct (nth_error xs i) as [x|] eqn:K;[|apply nth_error_None in K;lia].
      pose proof (nth_error_In _ _ K) as X;unfold ports,jobs;assert (J:nth_error (map job xs) i=Some (job x)) by (now rewrite nth_error_map,K).
      rewrite (nth_error_nth (map job xs) i [] J),Q,B by assumption;discriminate.
    - intros B x X;apply In_nth_error in X as [i K]. pose proof (nth_error_In _ _ K) as I.
      specialize (B i ltac:(unfold jobs;rewrite length_map;apply nth_error_Some;congruence)).
      unfold ports,jobs in B;assert (J:nth_error (map job xs) i=Some (job x)) by (now rewrite nth_error_map,K).
      rewrite (nth_error_nth (map job xs) i [] J),Q in B by assumption;destruct (bit x);intuition. }
  rewrite <-F in E;destruct (forallb bit xs);cbn;intuition discriminate.
Qed.

Definition pair_text l r pre post := pre++path_words l++path_words r++post.
Definition pair_edges l r at_:=edges (fst l) at_ (snd l)++edges (fst r) (at_+length (path_words l)) (snd r).
Definition pair_jobs w l r pre post :=
  let text:=pair_text l r pre post in let x:=length pre in let y:=x+length (path_words l) in
  let a:=endpoint (fst l) (snd l) in let b:=endpoint (fst r) (snd r) in
  let z:=literal_job w text (endpoint_at (fst l) (snd l) x) (endpoint_at (fst r) (snd r) y) (size a) (size b) in
  map (arc_trace w text) (pair_edges l r x)++[[z]].
Lemma path_bounds xs s p post : forall j,In j (edges s (length p) xs) ->
  let text:=p++(Intervals.prefix s++tail_words xs)++post in
  placed text (source_at j) (source j) /\ placed text (target_at j) (target j).
Proof. intros j I text;unfold text;rewrite <-app_assoc;now apply edge_pointers. Qed.
Lemma last_member {A} (xs:list A) d : xs<>[] -> In (last xs d) xs.
Proof. induction xs;[intuition|];intro N; destruct xs;[left;reflexivity|right;apply IHxs;discriminate]. Qed.
Lemma arc_finished w text a : PRAMNames.fits w text -> placed text (source_at a) (source a) ->placed text (target_at a) (target a) ->
  job_port (arc_trace w text a)=Nat.b2n (accepts_arrow a).
Proof.
  intros F P Q;destruct (arc_port _ _ _ F P Q) as [Positive E];unfold job_port;rewrite barrier_exact;auto.
  destruct P as [SB S],Q as [TB T];destruct (arrow_pram w text _ _ 0 _ _ (mark a) F SB TB S T) as [L _].
  change (Forall legal_stage (arc_trace w text a)) in L; apply (proj1 (Forall_forall _ _) L).
  apply last_member;unfold arc_trace, arrow_stages;discriminate.
Qed.

Definition endpoint_job w l r pre post:=
  let x:=length pre in let y:=x+length (path_words l) in
  literal_job w (pair_text l r pre post) (endpoint_at (fst l) (snd l) x) (endpoint_at (fst r) (snd r) y)
    (size (endpoint (fst l) (snd l))) (size (endpoint (fst r) (snd r))).
Lemma edges_count s x xs : length (edges s x xs)<=work_arrows xs.
Proof. revert s x;induction xs as [|[p t] xs IH]; intros;[reflexivity||cbn;lia|].
  specialize (IH t (x+size s));change (S (length (edges t (x+size s) xs))<=1+size t+work_arrows xs);lia. Qed.
Lemma all_map {A B} (f:A->B) (g:B->bool) xs : forallb g (map f xs)=forallb (fun x=>g (f x)) xs.
Proof. induction xs;simpl;congruence. Qed.
Theorem path_pair_pram w l r pre post : let n:=path_cost l+path_cost r in
  let jobs:=pair_jobs w l r pre post in let merge:=history (merge_program jobs) (merge_state jobs) in
  PRAMNames.fits w (pair_text l r pre post) ->
  Forall (Forall legal_stage) jobs /\ Forall legal_stage merge /\
  fleet_work jobs+work merge<=1200*(n+2)*(scan_depth (n+1)+1) /\
  fleet_span jobs+span merge<=1200*(scan_depth (n+1)+1) /\
  merge_jobs jobs=Nat.b2n (out (path_compare l r)).
Proof.
  intros n jobs merge F;set (text:=pair_text l r pre post) in *;set (x:=length pre);set (y:=x+length (path_words l)).
  set (left:=edges (fst l) x (snd l));set (right:=edges (fst r) y (snd r)).
  set (endtest:=literal_edge (endpoint (fst l) (snd l)) (endpoint (fst r) (snd r))).
  set (z:=endpoint_job w l r pre post).
  assert (Right:text=(pre++path_words l)++path_words r++post) by (unfold text,pair_text;apply app_assoc).
  assert (Addr:y=length (pre++path_words l)) by (unfold y,x;now rewrite length_app).
  assert (P:forall a, In a (left++right)->placed text (source_at a) (source a) /\ placed text (target_at a) (target a)).
  { intros a I;apply in_app_or in I as [I|I].
    - apply (path_bounds _ _ pre (path_words r++post) _ I).
    - unfold right in I;rewrite Addr in I;rewrite Right;apply (path_bounds _ _ _ post _ I). }
  assert (Ends:legal_stage z /\ stage_work z<=35 /\ stage_span z<=35 /\ lanes z=1 /\ completed z 0=Nat.b2n endtest).
  { unfold z,endpoint_job;apply literal_port;auto.
    - unfold pair_text,path_words at 1;rewrite <-app_assoc;apply endpoint_pointer.
    - fold text x y;rewrite Right,Addr; unfold path_words at 2; pose proof (endpoint_pointer (snd r) (fst r) (pre++path_words l) post) as E; now rewrite !app_assoc in *. }
  assert (J:jobs=map (arc_trace w text) left++map (arc_trace w text) right++[[z]]) by (unfold jobs,pair_jobs,pair_edges;rewrite map_app;now rewrite app_assoc).
  pose proof (path_fleet w l pre (path_words r++post) F) as [L [LW [LS _]]].
  change (Forall (Forall legal_stage) (map (arc_trace w text) left)) in L.
  change (fleet_work (map (arc_trace w text) left)<=1000*path_cost l*(scan_depth (path_cost l)+1)) in LW.
  change (fleet_span (map (arc_trace w text) left)<=1000*(scan_depth (path_cost l)+1)) in LS.
  assert (RF:fits w ((pre++path_words l)++path_words r++post)) by (now rewrite <-Right).
  destruct (path_fleet w r (pre++path_words l) post RF) as [R [RW [RS _]]].
  rewrite <-Right,<-Addr in R,RW,RS;fold right in R,RW,RS.
  assert (C:length jobs<=n+1).
  { rewrite J,!length_app,!length_map;cbn [length];unfold left,right,n,path_cost;
    pose proof (edges_count (fst l) x (snd l));pose proof (edges_count (fst r) y (snd r));lia. }
  destruct (conjunction_run (length jobs) 0 1 2 (merge_state jobs)) as [ML [MW [MS _]]];fold merge in ML,MW,MS.
  destruct Ends as [Z [ZW [ZS [ZL ZV]]]]. split.
  - rewrite J,!Forall_app;intuition (auto using Forall_cons,Forall_nil).
  - split;[exact ML|]. pose proof (scan_depth_mono (length jobs) (n+1) C) as DC.
    pose proof (scan_depth_mono (path_cost l) (n+1) ltac:(unfold n;lia)) as DL.
    pose proof (scan_depth_mono (path_cost r) (n+1) ltac:(unfold n;lia)) as DR.
    split.
    + rewrite J,!fleet_work_app,fleet_work_cons,work_cons;change (fleet_work []) with 0;change (work []) with 0.
      set (d:=scan_depth (n+1)+1) in *.
      eapply Nat.le_trans with (m:=1000*path_cost l*d+(1000*path_cost r*d+(35+0+0))+32*(n+2)*d).
      { apply Nat.add_le_mono.
        - apply Nat.add_le_mono;[eapply Nat.le_trans;[exact LW|apply Nat.mul_le_mono_l;unfold d;lia]|].
          apply Nat.add_le_mono;[eapply Nat.le_trans;[exact RW|apply Nat.mul_le_mono_l;unfold d;lia]|lia].
        - eapply Nat.le_trans;[exact MW|apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l;lia|unfold d;lia]]. }
      assert (D:1<=d) by (unfold d;lia). unfold n; clear -D;nia.
    + split.
      * rewrite J,!fleet_span_app,fleet_span_cons,span_cons;change (fleet_span []) with 0;change (span []) with 0;apply Nat.le_trans with (m:=1000*(scan_depth (n+1)+1)+32*(scan_depth (n+1)+1)).
        { apply Nat.add_le_mono;[repeat apply Nat.max_lub;[eapply Nat.le_trans;[exact LS|lia]|eapply Nat.le_trans;[exact RS|lia]|lia|lia]|eapply Nat.le_trans;[exact MS|lia]]. } lia.
      * set (f:=fun a:option arrow=>match a with Some a=>arc_trace w text a | None=>[z] end).
        set (bit:=fun a:option arrow=>match a with Some a=>accepts_arrow a|None=>endtest end).
        set (tasks:=map (@Some arrow) (left++right)++[None]).
        assert (JM:jobs=map f tasks) by
          (unfold tasks;rewrite J,map_app,map_map,map_app;reflexivity || now rewrite app_assoc).
        rewrite JM;rewrite (all_results f bit tasks).
        -- rewrite (paths_bit l r x y);unfold path_bits,tasks;rewrite forallb_app,all_map;cbn [forallb bit];rewrite andb_true_r;reflexivity.
        -- unfold tasks;intros a I;apply in_app_or in I as [I|[<-|[]]].
           ++ apply in_map_iff in I as [j [<- I]];apply arc_finished;auto;apply P;assumption.
           ++ exact ZV.
Qed.
