From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget BlockNames PRAMScan PRAMNames PRAMProgram PRAMTables PRAMViews
  PRAMClassifier PRAMClassifyProgram PRAMInlineProgram PRAMState PRAMMarks PRAMPaths PRAMPathPair.
Import ListNotations.

(** The two arguments to a name query can come from independent banks.
    Here the candidate's address and length are produced by a cached
    classification and the actual argument's interval by its use site. *)
Definition pair_input (v:bank) arg len:=fun i=>match i with 0=>v 0 |1=>v 1 |2=>v 2 |3=>arg |_=>len end.
Definition named i:=ReadAt RightBank (plusE (Var PivotReg) i).
Definition probe4:=Publish Lane
  (Select (eqE (named (Var LowReg)) (named (Var KeyReg)))
    (eqE (named (plusE (Var LowReg) (Var MidReg))) (named (plusE (Var KeyReg) (Var MidReg)))) (Const 0)).
Definition at_level n h :=Assign PivotReg (Const (h*n))
  (Assign MidReg (minusE (Var HighReg) (Const (2^h))) probe4).
Fixpoint find_level n k :=match k with 0=>at_level n 0 | S r=>
  Branch (ltE (Var HighReg) (Const (2^(S r)))) (find_level n r) (at_level n (S r)) end.
Definition apply_code n :=let get:=fun i=>ReadAt LeftBank (Const i) in
  Branch (eqE (get 0) (Const 1)) (Publish Lane (Const 1))
    (Branch (eqE (get 0) (Const 2))
      (Assign HighReg (get 4) (Branch (eqE (Var HighReg) (get 2))
        (Assign LowReg (get 3) (Assign KeyReg (get 1) (find_level n (scan_depth n)))) (Publish Lane (Const 0))))
      (Publish Lane (Const 0))).
Lemma level_select n k m i rho : 0<rho HighReg -> Nat.log2 (rho HighReg)<=k ->
  execute m i rho (find_level n k)=execute m i rho (at_level n (Nat.log2 (rho HighReg))).
Proof.
  intros P;induction k;intro L;[replace (Nat.log2 (rho HighReg)) with 0 by lia;reflexivity|].
  cbn [find_level execute ltE eval calculate];destruct (Nat.ltb_spec (rho HighReg) (2^S k)) as [B|B];cbn [Nat.b2n Nat.eqb].
  - apply IHk;apply Nat.log2_lt_pow2 in B;lia.
  - apply Nat.log2_le_mono in B;rewrite Nat.log2_pow2 in B by lia;now replace (Nat.log2 (rho HighReg)) with (S k) by lia.
Qed.
Lemma budget_probe n k : budget (find_level n k)<=50+5*k.
Proof. induction k;cbn [find_level at_level probe4 named budget expression_bound plusE minusE ltE eqE];
  cbn [Nat.max Nat.add] in *;lia. Qed.
Lemma apply_budget n : budget (apply_code n)<=100+5*scan_depth n.
Proof. pose proof (budget_probe n (scan_depth n));cbn [apply_code budget expression_bound eqE];lia. Qed.
Lemma reads_probe w text i rho h a b len :
  0<len -> a+len<=length text -> b+len<=length text -> h=Nat.log2 len ->
  rho LowReg=a -> rho KeyReg=b -> rho HighReg=len ->forall bank0,
  PRAMNames.fits w text ->
  execute (banks bank0 (level_bank w text)) i rho (at_level (length text) h)=
  (i,Nat.b2n (range_query w text a b len)).
Proof.
  intros P A B -> Ra Rb Rl xs F.
  cbn [at_level execute eval setreg probe4 named plusE minusE eqE calculate banks];rewrite Ra,Rb,Rl.
  pose proof (Nat.log2_spec len P);pose proof (Nat.pow_nonzero 2 (Nat.log2 len) ltac:(lia)).
  rewrite !stored_name by lia.
  unfold range_query,padded,array;rewrite (proj1 (valid_block_table _ _ _ F)).
  repeat match goal with |- context[?k<?length text] => rewrite (proj2 (Nat.ltb_lt k (length text)) ltac:(lia)) end.
  cbn [Nat.eqb];destruct (nth a _ 0=?nth b _ 0);reflexivity.
Qed.
Definition candidate_ok n v:=match v with Candidate p len=>0<len /\ p+len<=n | _=>True end.
Definition result_stage w text v arg len := Stage 1 (banks (pair_input v arg len) (level_bank w text))
   (apply_code (length text)) (fun _=>snd (execute (banks (pair_input v arg len) (level_bank w text)) 0 initialized (apply_code (length text)))).
Theorem apply_answer w text answer v a len :
  PRAMNames.fits w text -> candidate_ok (length text) answer ->
  (forall i,i<3->v i=field answer i) -> a+len<=length text ->
  let s:=result_stage w text v a len in
  legal_stage s /\ stage_work s<=100+5*scan_depth (length text) /\ stage_span s<=100+5*scan_depth (length text) /\
  completed s 0=Nat.b2n (accepts_range w text answer a len).
Proof.
  intros F C V A s;destruct (static_bound s 1 (100+5*scan_depth (length text)) ltac:(reflexivity) (apply_budget _)) as [W T].
  assert (E:forall i,execute (inputs s) i initialized (local s)=(i,Nat.b2n (accepts_range w text answer a len))).
  { intro i;cbn [s result_stage inputs local apply_code execute eval eqE calculate banks pair_input];rewrite !V by lia.
    destruct answer as [| |b size];cbn [field accepts_range candidate_ok Nat.eqb Nat.b2n] in *;try reflexivity.
    cbn [setreg];destruct (Nat.eqb_spec len size) as [<-|D];cbn [Nat.b2n Nat.eqb andb];[|reflexivity].
    set (rho:=setreg KeyReg _ _);set (n:=length text).
    rewrite level_select by (change (rho HighReg) with len;unfold n,scan_depth;pose proof (Nat.log2_le_mono len (length text) ltac:(lia));lia).
    apply reads_probe;cbn [rho setreg];intuition. }
  assert (L:legal_stage s).
  { split;unfold write_at;intros;rewrite ?E in *;cbn [fst snd] in *;auto.
    split;auto;change (snd (execute (inputs s) 0 initialized (local s))=Nat.b2n (accepts_range w text answer a len));now rewrite E. }
  split;[exact L|];split;[lia|];split;[exact T|]. rewrite barrier_exact by (auto||exact Nat.lt_0_1).
  change (snd (execute (inputs s) 0 initialized (local s))=Nat.b2n (accepts_range w text answer a len));now rewrite E.
Qed.

Definition three_port tr v:= let s:=last tr (scalar 0) in lanes s=3 /\ forall i,i<3->output s i=field v i.
Lemma three_last pre s v : lanes s=3 -> (forall i,i<3->output s i=field v i) -> three_port (pre++[s]) v.
Proof. unfold three_port;rewrite last_append_one;auto. Qed.
Lemma keep_suffix {A} (pre tail:list A) d : tail<>[] -> last (pre++tail) d=last tail d.
Proof. revert tail;induction pre as [|a pre IH];intros tail N;[reflexivity|].
  destruct tail as [|b tail];[contradiction|];cbn [List.app];destruct pre as [|b' pre];[reflexivity|];apply IH;discriminate. Qed.
Lemma after_port w top rows ends base t ps : three_port (after_position w top rows ends base t ps)
  (classify_ranges w top rows ends base t ps).
Proof.
  unfold after_position,classify_ranges,three_port;destruct (_=?_);
    [|destruct (_<?_);[destruct (_<?_)|]];
    try solve [split;[reflexivity|intros [|[|i]] I;reflexivity]].
  all: unfold check_chosen;repeat rewrite app_comm_cons;rewrite last_append_one;
    split;[reflexivity|];intros [|[|i]] I;cbn [write_answer output];
    destruct (PRAMCompare.row_check _ _ _ _ _ _ _);reflexivity.
Qed.
Lemma full_class_port w top pre post front back d T root b :
  let rows:=pre++PRAMClosed.annotated d T++post in let text:=section_text rows in
  length front=length pre -> PRAMNames.fits w text -> Forall (fun x=>snd x<top) rows -> closed 0 T ->
  let tr:=classify_stages w top rows (front++sizes T++back) (length pre) (size T) root (PRAMClosed.annotated root b) in
  let v:=lower (length pre) (classify b T) in three_port tr v.
Proof.
  intros rows text L F D CT tr out;unfold tr,classify_stages;rewrite PRAMClosed.annotated_size.
  assert (Pattern:map (PRAMPattern.local_piece root) (PRAMClosed.annotated root b)=Intervals.pattern 0 b) by
    (rewrite <- (Nat.add_0_r root) at 2;apply PRAMPattern.annotation_pattern).
  destruct (Nat.leb_spec (size b) (size T)) as [S|B].
  - unfold three_port;rewrite keep_suffix by (unfold after_position;discriminate).
    rewrite Pattern;unfold out;rewrite <- (ranges_classify w top pre post b d T front back L F D CT);apply after_port.
  - destruct (pair_program w top pre post front back d T root b L F D CT) as [_ [_ [_ [s [I E]]]]].
    unfold classify_stages in I;rewrite PRAMClosed.annotated_size,(proj2 (Nat.leb_gt _ _) B) in I;
      destruct I as [<-|[]];split;auto;reflexivity.
Qed.
Lemma lower_safe w top pre post (front back:list nat) d T b :
  let rows:=pre++PRAMClosed.annotated d T++post in let text:=section_text rows in
  length front=length pre -> PRAMNames.fits w text -> Forall (fun x=>snd x<top) rows -> closed 0 T ->
  candidate_ok (length text) (lower (length pre) (classify b T)).
Proof.
  intros rows text L F D C;destruct (one_test_per_pair b T C) as [E Z];destruct (classify b T) as [| |pos value];try exact I.
  destruct (Z pos value eq_refl) as [_ [Q Closed]];destruct (candidate_interval T pos value Q) as (xs&ys&A&B).
  apply (f_equal (@length _)) in A;rewrite !length_app,!prefix_length in A.
  unfold candidate_ok,text,section_text,rows;rewrite length_map,!length_app,PRAMClosed.annotated_size;
    cbn [lower];pose proof (MarkedCursor.tree_positive value);lia.
Qed.
Theorem shared_demand_run w top pre post front back d T root b a arg :
  let rows:=pre++PRAMClosed.annotated d T++post in let text:=section_text rows in
  let tr:=classify_stages w top rows (front++sizes T++back) (length pre) (size T) root (PRAMClosed.annotated root b) in
  let s:=result_stage w text (completed (last tr (scalar 0))) arg (size a) in
  length front=length pre -> PRAMNames.fits w text -> Forall (fun x=>snd x<top) rows -> closed 0 T ->
  arg+size a<=length text -> slice text arg (size a)=Intervals.prefix a ->
  Forall legal_stage (tr++[s]) /\
  work (tr++[s])<=1150*(size b+1)*(scan_depth (size b)+1)+100+5*scan_depth (length text) /\
  span (tr++[s])<=1150*(scan_depth (size b)+1)+100+5*scan_depth (length text) /\
  (completed s 0=1 <-> substitute 0 a b=T).
Proof.
  intros rows text tr s L F D C AB AT;set (roll:=last tr (scalar 0)).
  destruct (pair_program w top pre post front back d T root b L F D C) as [Good [W [R _]]];fold rows tr in Good,W,R.
  destruct (full_class_port w top pre post front back d T root b L F D C) as [Wide Read];fold rows tr roll in Wide,Read.
  assert (N:tr<>[]) by (intro E;unfold roll in Wide;rewrite E in Wide;discriminate).
  assert (G:legal_stage roll) by (apply (proj1 (Forall_forall _ _) Good),last_member;assumption).
  assert (V:forall k,k<3->completed roll k=field (lower (length pre) (classify b T)) k) by
    (intros k K;rewrite barrier_exact;auto;lia).
  pose proof (lower_safe w top pre post front back d T b L F D C) as Safe.
  destruct (apply_answer w text _ _ arg (size a) F Safe V AB) as (P&A&B&out);fold roll in s;fold s in P,A,B,out.
  split;[apply Forall_app;split;auto;now constructor|];rewrite work_app,span_app,work_cons,span_cons;
  change (work []) with 0;change (span []) with 0;split;[lia|];split;[lia|].
  rewrite out;pose proof (classified_argument w top pre post b d T front back a arg L F D C AB AT) as Q;
    rewrite (ranges_classify _ _ _ _ _ _ _ _ _ L F D C) in Q;fold text rows in Q.
  destruct (accepts_range _ _ _ _ _);cbn;tauto || intuition discriminate.
Qed.
