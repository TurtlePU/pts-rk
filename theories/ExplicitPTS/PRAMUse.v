From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals BlockNames PRAMScan PRAMNames PRAMProgram PRAMTables
  PRAMRows PRAMClosed PRAMViews PRAMClassifier PRAMClassifyProgram PRAMInlineProgram PRAMJobs PRAMState
  PRAMBatch PRAMCatalog PRAMPathPair PRAMApply.
Import ListNotations.

Definition select_large n h:=Command n 0 0 1 (Publish Lane (ltE (Const h) (ReadAt LeftBank Lane))).
Definition big_stages h (fs:catalog) :=[select_large (length fs) h]++scan_commands (length fs) 1 (scan_depth (length fs)).
Definition classes fs : PRAMState.store:=fun _ i=>dom_size (nth i fs None).
Lemma same_before a b n : (forall i,i<n->a i=b i) -> forall i,i<=n -> before a i=before b i.
Proof. intros E [|i] I;cbn [before];auto with arith. Qed.
Lemma big_prefix h fs : let st:=run (big_stages h fs) (classes fs) in let tr:=history (big_stages h fs) (classes fs) in
  (forall j,j<=length fs ->before (st 1) j=big_number h fs j) /\ Forall legal_stage tr /\
  work tr<=24*(length fs+1)*(scan_depth (length fs)+1) /\ span tr<=24*(scan_depth (length fs)+1).
Proof.
  intros st tr;set (n:=length fs);set (c:=select_large n h);set (m:=transition c (classes fs)).
  destruct (command_lane c (classes fs) ltac:(intros;reflexivity)) as [L E].
  assert (M:forall i,i<n->m 1 i=big_flag h fs i).
  { intros i I;specialize (E _ I);unfold m;change 1 with (destination c);rewrite E;
    unfold c,select_large,big_flag;cbn [incoming left_port lane_program execute snd eval ltE calculate banks classes];
    unfold classes;destruct (_<?_);reflexivity. }
  destruct (scan_linked n 1 (scan_depth n) m) as [A [B [W S]]].
  split.
  - intros j J;unfold big_number;fold n;rewrite scan_exclusive by lia.
    unfold st,big_stages;fold n c;cbn [List.app run];fold m;rewrite (same_before _ _ n A j J),scan_exclusive by lia;apply prefix_agrees;intros i I;apply M;lia.
  - change tr with (as_stage c (classes fs)::history (scan_commands n 1 (scan_depth n)) m).
    split;[now constructor|];rewrite work_cons,span_cons;
      pose proof (uniform_blocks c (classes fs) 8 ltac:(simpl;lia)) as [CW CS];change (width c) with n in CW;nia.
Qed.
Definition select_port fs (rs:sites)(counts:bank) :=
  let n:=length fs in let m:=length rs in
  banks (packed m (fun k=>fst (nth k rs (0,0))) (fun k=>snd (nth k rs (0,0))))
   (packed n (fun i=>body_size (nth i fs None)) (packed n (fun i=>dom_size (nth i fs None)) counts)).
Definition select_code n m h:=Assign LowReg (ReadAt LeftBank Lane)
 (Assign HighReg (ReadAt LeftBank (plusE Lane (Const m)))
 (Assign MidReg (ReadAt RightBank (Var LowReg))
 (Branch (ltE (Const h) (Var MidReg))
   (Branch (ltE (ReadAt RightBank (plusE (Const n) (Var HighReg))) (Var MidReg)) (Publish Lane (Const 0))
      (Assign KeyReg (Select (eqE (Var HighReg) (Const 0)) (Const 0)
        (ReadAt RightBank (plusE (Const (n+n)) (minusE (Var HighReg) (Const 1)))))
       (Publish Lane (plusE (Const (S m)) (plusE (Calc Times (Var KeyReg) (Const n)) (Var LowReg))))))
   (Publish Lane (plusE (Const 1) Lane))))).
Definition selector_stage fs rs h :=let n:=length fs in let m:=length rs in
  let im:=select_port fs rs (run (big_stages h fs) (classes fs) 1) in
  Stage m im (select_code n m h) (fun k=>snd (execute im k initialized (select_code n m h))).
Definition tagged_address (p:option nat):= match p with None=>0|Some a=>S a end.
Lemma selectors_real fs rs h :
  let s:=selector_stage fs rs h in legal_stage s /\ stage_work s<=90*length rs /\ stage_span s<=90 /\
  forall k i j,nth_error rs k=Some (i,j) -> i<length fs -> j<length fs ->
  completed s k=tagged_address (job_index fs h (length rs) k i j).
Proof.
  intro s;set (n:=length fs);set (m:=length rs);set (counts:=run (big_stages h fs) (classes fs) 1).
  assert (D:forall k,fst (write_at s k)=k).
  { intro k;unfold write_at;cbn [s selector_stage inputs local select_code execute eval setreg];
    repeat match goal with |- context[if ?b then _ else _]=>destruct b end;reflexivity. }
  assert (L:legal_stage s) by (split;intros;rewrite ?D in *;auto).
  split;[exact L|];destruct (static_bound s m 90 ltac:(reflexivity) ltac:(cbn [s selector_stage local select_code budget expression_bound plusE minusE eqE ltE Nat.add Nat.max];lia)) as [W T].
  split;[nia|];split;auto;intros k i j K I J.
  assert (KM:k<m) by (unfold m;apply nth_error_Some;congruence).
  rewrite barrier_exact by assumption;cbn [s selector_stage output]; fold n m counts.
  cbn [select_code execute eval setreg select_port banks plusE minusE ltE eqE calculate];
    fold n m counts;replace (k+m) with (m+k) by lia;
    rewrite !(packed_right m _ _ k),!(packed_left m _ _ k KM);
    rewrite (nth_error_nth rs k (0,0) K);cbn [fst snd].
  rewrite !(packed_left n _ _ i I),!(packed_right n _ _ j),!(packed_left n _ _ j J).
  unfold job_index;destruct (Nat.ltb_spec h (body_size (nth i fs None))), (Nat.leb_spec (body_size (nth i fs None)) h);try lia;cbn [Nat.b2n Nat.eqb];try reflexivity.
  destruct (Nat.ltb_spec (dom_size (nth j fs None)) (body_size (nth i fs None))),
           (Nat.leb_spec (body_size (nth i fs None)) (dom_size (nth j fs None)));try lia;cbn [Nat.b2n Nat.eqb tagged_address];try reflexivity.
  rewrite <-Nat.add_assoc,!packed_right;pose proof (proj1 (big_prefix h fs) j ltac:(lia)) as B;fold counts in B.
  destruct j;cbn [before Nat.eqb] in *;rewrite ?Nat.sub_succ,?Nat.sub_0_r;rewrite <-B;fold n m counts;cbn [Nat.b2n Nat.eqb snd];lia.
Qed.

Definition receipt tr:=completed (last tr (scalar 0)).
Definition all_receipts (traces:list (list stage)) p :=receipt (nth (p/3) traces []) (p mod 3).
Lemma receipt_read runs j tr p : nth_error runs j=Some tr -> p<3 ->
  all_receipts runs (3*j+p)=receipt tr p.
Proof.
  intros E P;unfold all_receipts;replace (3*j+p) with (p+j*3) by lia;
    rewrite Nat.div_add,Nat.Div0.mod_add,Nat.div_small,Nat.mod_small by lia;
    cbn [Nat.add];now rewrite (nth_error_nth runs j [] E).
Qed.
Definition gather k selectors traces := let im:=banks selectors (all_receipts traces) in
  let p:=Assign KeyReg (ReadAt LeftBank (Const k))
    (Publish Lane (Select (eqE (Var KeyReg) (Const 0)) (Const 0)
        (ReadAt RightBank (plusE (Calc Times (Const 3) (minusE (Var KeyReg) (Const 1))) Lane)))) in
  Stage 3 im p (fun i=>snd (execute im i initialized p)).
Lemma gather_ok k selectors runs : legal_stage (gather k selectors runs) /\
  stage_work (gather k selectors runs)<=70 /\ stage_span (gather k selectors runs)<=25.
Proof.
  set (s:=gather k selectors runs);assert (D:forall i,fst (write_at s i)=i) by (intro;reflexivity).
  split;[split;intros;rewrite ?D in *;auto|];pose proof (static_bound s 3 21 ltac:(reflexivity) ltac:(simpl;lia));lia.
Qed.
Lemma gather_at k sel runs i : i<3->completed (gather k sel runs) i=
  match sel k with 0=>0|S j=>all_receipts runs (3*j+i) end.
Proof.
  intro I;rewrite barrier_exact by (apply gather_ok||assumption).
  cbn [gather output execute eval eqE minusE plusE calculate setreg banks snd].
  destruct (sel k);[reflexivity|];cbn [Nat.eqb Nat.b2n];rewrite Nat.sub_succ,Nat.sub_0_r;reflexivity.
Qed.
Lemma pair_ports w top rows ends fs f g :
  layout rows ends fs -> PRAMNames.fits w (section_text rows) -> Forall (fun x=>snd x<top) rows ->
  (forall z,g=Some z->In (Some z) fs) ->forall p,p<3 ->
  receipt (pair_trace w top rows ends f g) p=field (pair_value f g) p.
Proof.
  intros A F D I p P;destruct (pair_cell w top rows ends fs f g A F D I) as [L _].
  assert (W:three_port (pair_trace w top rows ends f g) (pair_value f g)).
  { destruct f as [x|],g as [y|];try solve [split;[reflexivity|intros [|[|i]];reflexivity]].
    destruct (A y (I y eq_refl)) as [(pre&post&front&back&d&E&H&X&Y) CT];subst rows ends.
    unfold pair_trace,pair_value;rewrite <-E;apply full_class_port;assumption. }
  destruct W as [Wide Read];unfold receipt;rewrite barrier_exact;auto;[|lia].
  apply (proj1 (Forall_forall _ _) L),last_member;intro X;rewrite X in Wide;discriminate.
Qed.
Theorem selected_fields w top rows ends fs h rs k i j :
  layout rows ends fs -> PRAMNames.fits w (section_text rows) -> Forall (fun x=>snd x<top) rows ->
  i<length fs ->j<length fs -> nth_error rs k=Some (i,j) ->
  let runs:=batch_traces w top rows ends fs h rs in
  let g:=gather k (completed (selector_stage fs rs h)) runs in
  forall p,p<3->completed g p=field (pair_value (nth i fs None) (nth j fs None)) p.
Proof.
  intros A F D I J K runs g p P;unfold g;rewrite gather_at by assumption;
    rewrite (proj2 (proj2 (proj2 (selectors_real fs rs h))) k i j K I J).
  pose proof (pair_ports w top rows ends fs (nth i fs None) (nth j fs None) A F D (member_read fs j) p P) as Read.
  pose proof (batch_selection w top rows ends fs h rs k i j A F D I J K) as Ch.
  destruct (job_index fs h (length rs) k i j) as [a|] eqn:Addr;[|rewrite Ch;reflexivity].
  cbn [tagged_address];assert (At:nth_error runs a=Some (pair_trace w top rows ends (nth i fs None) (nth j fs None))).
  { unfold job_index in Addr;destruct (_<=?h) eqn:S;[injection Addr as <-;apply site_trace;auto;now apply Nat.leb_le|].
    destruct (_<=?dom_size _) eqn:B;try discriminate;injection Addr as <-.
    apply cached_trace;[apply nth_error_nth';assumption|apply nth_error_nth';assumption|apply Nat.leb_gt in S;apply Nat.leb_le in B;lia]. }
  rewrite (receipt_read runs a _ p At P);exact Read.
Qed.
Theorem nested_use_result w top rows ends fs h rs k i j x y a arg :
  layout rows ends fs -> PRAMNames.fits w (section_text rows) -> Forall (fun z=>snd z<top) rows ->
  nth_error fs i=Some (Some x) -> nth_error fs j=Some (Some y) -> nth_error rs k=Some (i,j) ->
  arg+size a<=length (section_text rows) -> slice (section_text rows) arg (size a)=Intervals.prefix a ->
  let g:=gather k (completed (selector_stage fs rs h)) (batch_traces w top rows ends fs h rs) in
  let q:=result_stage w (section_text rows) (completed g) arg (size a) in
  Forall legal_stage [g;q] /\ work [g;q]<=170+5*scan_depth (length rows) /\
  span [g;q]<=125+5*scan_depth (length rows) /\ (completed q 0=1 <-> substitute 0 a (codomain x)=domain y).
Proof.
  intros A F D X Y K AB AT g q;assert (I:i<length fs) by (apply nth_error_Some;congruence).
  assert (J:j<length fs) by (apply nth_error_Some;congruence).
  pose proof (selected_fields w top rows ends fs h rs k i j A F D I J K) as V;fold g in V.
  rewrite (nth_error_nth fs i None X),(nth_error_nth fs j None Y) in V.
  destruct (A y (nth_error_In _ _ Y)) as [(pre&post&front&back&d&E&L&R&S) CT];subst rows ends.
  cbn [pair_value] in V;rewrite <-E in V;set (rows:=pre++annotated d (domain y)++post) in *;set (text:=section_text rows) in *.
  destruct (apply_answer w text _ _ arg (size a) F (lower_safe w top pre post front back d (domain y) (codomain x) L F D CT) V AB) as (Good&W&T&VQ);fold q in Good,W,T,VQ.
  destruct (gather_ok k (completed (selector_stage fs rs h)) (batch_traces w top rows (front++sizes (domain y)++back) fs h rs)) as [G [GW GS]];fold g in G,GW,GS.
  assert (Len:length text=length rows) by (unfold text,section_text;apply length_map).
  change (legal_stage q) in Good;change (stage_work q<=100+5*scan_depth (length text)) in W;change (stage_span q<=100+5*scan_depth (length text)) in T.
  split;[constructor;[exact G|constructor;[exact Good|constructor]]|];rewrite !work_cons,!span_cons;change (work []) with 0;change (span []) with 0;rewrite Len in W,T;split;[lia|];split;[lia|].
  pose proof (classified_argument w top pre post (codomain x) d (domain y) front back a arg L F D CT AB AT) as Q.
  rewrite (ranges_classify _ _ _ _ _ _ _ _ _ L F D CT) in Q;fold text rows in Q;change (completed q 0=Nat.b2n (accepts_range w text (lower (length pre) (classify (codomain x) (domain y))) arg (size a))) in VQ;rewrite VQ.
  destruct (accepts_range _ _ _ _ _);cbn;tauto || intuition discriminate.
Qed.
