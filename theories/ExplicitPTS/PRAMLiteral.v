From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PairSchedule BlockNames CompactViews RecordRequests
  PRAMScan PRAMNames PRAMProgram PRAMTables PRAMClassifier PRAMRows PRAMViews PRAMInline PRAMInlineProgram
  PRAMClassifyProgram PRAMJobs PRAMState PRAMPaths PRAMPathPair PRAMApply PRAMBorrow.
Import ListNotations.

Inductive fragment:=immediate (t:token)|region (start count:nat).
Definition words_of text f:=match f with immediate t=>[t]|region p n=>slice text p n end.
Definition width_of f:=match f with immediate _=>1|region _ n=>n end.
Definition valid (text:list token) f:=match f with immediate _=>True |region p n=>0<n /\ p+n<=length text end.
Definition literal_program tok dst:=Publish Lane (eqE (ReadAt LeftBank (Const dst)) (Const (token_word tok))).
Definition literal_stage text tok dst :=let m:=banks (tokens_at text) empty in
  Stage 1 m (literal_program tok dst) (fun _=>Nat.b2n (tokens_at text dst=?token_word tok)).
Definition fragment_stage w text dst f:=match f with
  | immediate tok=>literal_stage text tok dst
  | region p n=>result_stage w text (field (Candidate dst n)) p n end.
Definition matches text dst f:=if list_eq_dec token_eq (words_of text f) (slice text dst (width_of f)) then true else false.
Lemma fragment_reads w text dst f : PRAMNames.fits w text -> valid text f -> dst+width_of f<=length text ->
  let s:=fragment_stage w text dst f in
  legal_stage s /\ stage_work s<=100+5*scan_depth (length text) /\ stage_span s<=100+5*scan_depth (length text) /\
  completed s 0=Nat.b2n (matches text dst f).
Proof.
  intros F V B s;destruct f as [tok|p n];cbn [width_of valid] in *.
  - assert (L:legal_stage s) by (split;intros;cbn [s fragment_stage literal_stage write_at local inputs literal_program execute eval eqE calculate fst snd banks output] in *;auto).
    pose proof (static_bound s 1 7 ltac:(reflexivity) ltac:(simpl;lia)) as [W T];split;auto;split;[lia|];split;[lia|].
    rewrite barrier_exact by (auto||exact Nat.lt_0_1);unfold matches;cbn [s fragment_stage literal_stage output words_of width_of];rewrite (slice_one text (rank_token 0) dst) by lia.
    unfold tokens_at;destruct (list_eq_dec _ _ _) as [X|X];[injection X as ->;now rewrite Nat.eqb_refl|].
    destruct (Nat.eqb_spec (token_word (nth dst text (rank_token 0))) (token_word tok));auto.
    apply token_word_inj in e;congruence.
  - destruct (apply_answer w text (Candidate dst n) (field (Candidate dst n)) p n F (conj (proj1 V) B) ltac:(auto) (proj2 V)) as (L&W&T&Q).
    split;[exact L|];split;[exact W|];split;[exact T|]. change (completed (result_stage w text (field (Candidate dst n)) p n) 0=Nat.b2n (matches text dst (region p n))).
    rewrite Q;cbn [accepts_range];rewrite Nat.eqb_refl;apply f_equal,Bool.eq_true_iff_eq;cbn [andb].
    rewrite range_query_correct by (tauto||assumption);unfold matches;cbn [words_of width_of];destruct (list_eq_dec _ _ _);intuition discriminate.
Qed.
Definition base_fragment starts counts x:=match x with known_rank r=>immediate (rank_token r)
  | _=>region (starts x) (counts x) end.
Definition fragments starts counts f:=let read:=base_fragment starts counts in
  match f with single x=>[read x]|virtual_product x y=>[immediate (binary_token prod_tag);read x;read y] end.
Definition base_layout text starts counts a :=forall (x:base),match x with known_rank _=>True|_=>
  placed text (starts x) (fetch a x) /\ counts x=size (fetch a x) end.
Lemma base_fragments text starts counts a f:base_layout text starts counts a ->
  Forall (valid text) (fragments starts counts f) /\
  flat_map (words_of text) (fragments starts counts f)=Intervals.prefix (value a f).
Proof.
  intro B;assert (A:forall x,valid text (base_fragment starts counts x) /\
             words_of text (base_fragment starts counts x)=Intervals.prefix (fetch a x)).
  { intro x;specialize (B x);destruct x;[| |split;auto;reflexivity];destruct B as [[P Q] K];
      cbn [base_fragment valid words_of];rewrite K;pose proof (MarkedCursor.tree_positive (fetch a ltac:(match type of Q with context[fetch a ?x]=>exact x end)));tauto. }
  destruct f as [x|x y];cbn [fragments flat_map value Intervals.prefix];destruct (A x) as [V P].
  - split;[constructor;auto|now rewrite P,app_nil_r].
  - destruct (A y) as [W Q];split;[constructor;[exact I|constructor;[exact V|now constructor]]|];
    rewrite P,Q,app_nil_r;reflexivity.
Qed.

Definition total_width xs:=fold_right (fun f n=>width_of f+n) 0 xs.
Fixpoint offsets pos (xs:list fragment) :=match xs with []=>[]|f::rest=>(pos,f)::offsets (pos+width_of f) rest end.
Definition assertion text (q:nat*fragment):=matches text (fst q) (snd q).
Lemma chunks_match text xs p :Forall (valid text) xs -> p+total_width xs<=length text ->
  (forallb (assertion text) (offsets p xs)=true <-> flat_map (words_of text) xs=slice text p (total_width xs)).
Proof.
  revert p;induction xs as [|f xs IH]; intros p V P;[simpl;tauto|]. inversion V as [|? ? F R];subst.
  change (p+(width_of f+total_width xs)<=length text) in P.
  change (matches text p f && forallb (assertion text) (offsets (p+width_of f) xs)=true <->
    words_of text f++flat_map (words_of text) xs=slice text p (width_of f+total_width xs)).
  rewrite andb_true_iff,IH,slice_split by (auto||lia);unfold matches;destruct (list_eq_dec _ _ _) as [X|X];split;
    try (intros [? ->];congruence);try (intros [? _];discriminate).
  - rewrite X;intro E;split;[auto|now apply app_inv_head in E].
  - intro E;assert (SL:length (words_of text f)=length (slice text p (width_of f))).
    { rewrite exact_length by lia;destruct f;[reflexivity|cbn [words_of width_of valid] in *;apply exact_length;tauto]. }
    apply split_equal in E as [Q _];[contradiction|exact SL].
Qed.
Lemma offset_inputs text xs p : Forall (valid text) xs ->p+total_width xs<=length text ->
  Forall (fun q=>valid text (snd q) /\fst q+width_of (snd q)<=length text) (offsets p xs).
Proof. revert p;induction xs;intros p Q P;cbn [offsets];constructor;inversion Q;subst;
  change (p+(width_of a+total_width xs)<=length text) in P;cbn [fst snd];[split;auto;lia|apply IHxs;auto;lia]. Qed.
Lemma offsets_count p xs:length (offsets p xs)=length xs.
Proof. revert p;induction xs;intros;cbn [length offsets];now rewrite ?IHxs. Qed.
Definition literal_jobs w text dst n xs:=if total_width xs=?n then
  map (fun q=>[fragment_stage w text (fst q) (snd q)]) (offsets dst xs) else [[scalar 0]].
Definition all_cost jobs:=fleet_work jobs+work (history (merge_program jobs) (merge_state jobs)).
Definition all_span jobs:=fleet_span jobs+span (history (merge_program jobs) (merge_state jobs)).
Lemma valid_total text xs : Forall (valid text) xs -> length (flat_map (words_of text) xs)=total_width xs.
Proof. induction 1;[reflexivity|]. cbn [flat_map total_width fold_right];rewrite length_app,IHForall;
  destruct x;[reflexivity|cbn [valid width_of words_of] in *;rewrite exact_length by lia;reflexivity]. Qed.
Lemma counted {A} (xs:list A):fold_right (fun _ n=>1+n) 0 xs=length xs.
Proof. induction xs as [|a xs IH];[reflexivity|];change (S (fold_right (fun (_:A) n=>1+n) 0 xs)=S (length xs));now rewrite IH. Qed.
Theorem literal_fleet w text dst n xs :
  PRAMNames.fits w text -> Forall (valid text) xs ->dst+n<=length text ->length xs<=3 ->
  let jobs:=literal_jobs w text dst n xs in
  Forall (Forall legal_stage) jobs /\ Forall legal_stage (history (merge_program jobs) (merge_state jobs)) /\
  all_cost jobs<=1000+15*scan_depth (length text) /\ all_span jobs<=400+5*scan_depth (length text) /\
  (merge_jobs jobs=1 <->flat_map (words_of text) xs=slice text dst n).
Proof.
  intros F V P N jobs;pose proof (conjunction_run (length jobs) 0 1 2 (merge_state jobs)) as [L [W [R _]]];fold (merge_program jobs) in L,W,R.
  assert (Len:length jobs<=3) by (unfold jobs,literal_jobs;destruct (_=?_);[now rewrite length_map,offsets_count|simpl;lia]).
  assert (Depth:scan_depth (length jobs)<=2) by (apply (scan_depth_mono (length jobs) 3 Len)).
  unfold all_cost,all_span;unfold jobs,literal_jobs;destruct (Nat.eqb_spec (total_width xs) n) as [E|B].
  - subst n;set (reqs:=offsets dst xs);set (mk:=fun q:nat*fragment=>[fragment_stage w text (fst q) (snd q)]).
    assert (Es:jobs=map mk reqs) by (unfold jobs,literal_jobs,mk,reqs;now rewrite Nat.eqb_refl).
    assert (H:forall q,In q reqs->let s:=fragment_stage w text (fst q) (snd q) in
          legal_stage s /\stage_work s<=100+5*scan_depth (length text) /\stage_span s<=100+5*scan_depth (length text) /\
          completed s 0=Nat.b2n (assertion text q)).
    { intros q I;pose proof (proj1 (Forall_forall _ _) (offset_inputs text xs dst V P)) as A;
      destruct (A q I) as [X Y];apply fragment_reads;assumption. }
    destruct (fleet_bounds mk reqs (fun _=>1) (100+5*scan_depth (length text)) (100+5*scan_depth (length text))
        ltac:(intros q I;destruct (H _ I) as [A [B [C D]]];unfold mk;split;[constructor;auto|];rewrite work_cons,span_cons;
          change (work []) with 0;change (span []) with 0;lia)) as [Legal [BW BS]].
    assert (J:fold_right (fun (_:nat*fragment) (n:nat)=>1+n) 0 reqs=length reqs) by apply counted.
    rewrite J in BW;assert (K:length reqs<=3) by (unfold reqs;now rewrite offsets_count).
    fold mk reqs;rewrite <-Es in *;split;[exact Legal|];split;[exact L|];split;[nia|];split;[lia|].
    rewrite Es,(all_results mk (assertion text) reqs) by (intros;apply (proj2 (proj2 (proj2 (H _ H0))))).
    rewrite <-chunks_match by assumption;fold reqs;destruct (forallb _ _);intuition discriminate.
  - assert (Es:jobs=[[scalar 0]]) by (unfold jobs,literal_jobs;now rewrite (proj2 (Nat.eqb_neq _ _) B)).
    rewrite <-Es;split;[rewrite Es;constructor;[constructor;[apply scalar_legal|constructor]|constructor]|];split;[exact L|].
    assert (C:fleet_work jobs<=3 /\ fleet_span jobs<=3) by
      (rewrite Es;pose proof (static_bound (scalar 0) 1 3 ltac:(reflexivity) ltac:(reflexivity));cbn [fleet_work fleet_span work span fold_right];lia).
    split;[nia|];split;[lia|];assert (M:merge_jobs jobs=0) by
      (rewrite Es;change (merge_jobs (map (fun _ : unit=>[scalar 0]) [tt])=Nat.b2n (forallb (fun _ : unit=>false) [tt]));apply all_results;intros;reflexivity).
    rewrite M;split;[discriminate|];intro E;apply (f_equal (@length _)) in E;rewrite valid_total,exact_length in E by assumption;contradiction.
Qed.

Theorem formula_demand w text ptr count a f dst T :
  PRAMNames.fits w text -> base_layout text ptr count a ->placed text dst T ->
  let jobs:=literal_jobs w text dst (size T) (fragments ptr count f) in
  Forall (Forall legal_stage) jobs /\ Forall legal_stage (history (merge_program jobs) (merge_state jobs)) /\
  all_cost jobs<=1000+15*scan_depth (length text) /\ all_span jobs<=400+5*scan_depth (length text) /\
  (merge_jobs jobs=1 <-> demand_value (Some (plain (value a f))) T=true).
Proof.
  intros F B [P Q] jobs;destruct (base_fragments text ptr count a f B) as [V E].
  destruct (literal_fleet w text dst (size T) (fragments ptr count f) F V P ltac:(destruct f;cbn;lia)) as (O&L&W&R&A).
  fold jobs in O,L,W,R,A;split;[exact O|];split;[exact L|];split;[exact W|];split;[exact R|];rewrite A,E,Q;cbn [demand_value];rewrite compare_view_exact;
    cbn [meaning];split;[apply prefix_inj|intros ->;reflexivity].
Qed.
Theorem weakened_demand w text ptr count a x k dst T :
  PRAMNames.fits w text -> base_layout text ptr count a ->placed text dst T -> closed 0 T ->
  let jobs:=literal_jobs w text dst (size T) (fragments ptr count (single x)) in
  Forall (Forall legal_stage) jobs /\ Forall legal_stage (history (merge_program jobs) (merge_state jobs)) /\
  all_cost jobs<=1000+15*scan_depth (length text) /\ all_span jobs<=400+5*scan_depth (length text) /\
  (merge_jobs jobs=1 <-> demand_value (Some (displaced k (fetch a x))) T=true).
Proof.
  intros F A P C jobs;destruct (formula_demand w text ptr count a (single x) dst T F A P) as (L&O&W&R&E).
  fold jobs in L,O,W,R,E;split;[exact L|];split;[exact O|];split;[exact W|];split;[exact R|];rewrite E;cbn [value demand_value];rewrite !compare_view_exact;
    cbn [meaning];rewrite weakening_at_closed_target by assumption;tauto.
Qed.
