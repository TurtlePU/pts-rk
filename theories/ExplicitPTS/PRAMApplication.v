From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectFirst PRAMRectMiddle PRAMRectEnd PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMStepMark PRAMArrows PRAMMarkIndex
 PRAMWordViews PRAMSourceCode PRAMHeads PRAMDescriptors PRAMRangePort PRAMProbeLevels PRAMRectangle PRAMRectPhysical PRAMCache PRAMController
 PRAMSimplePlan PRAMClassifyProgram PRAMOrdinaryRows PRAMPattern PRAMApply PRAMFreshRun PRAMInline.
Import ListNotations.

Definition query_tag (s:store) r:=if s 320 r=?5 then
 let i:=s 284 (s 327 r) in if i=?0 then 0 else s 285 (i-1) else s 242 r.
Definition query_addr (s:store) r:=if s 320 r=?5 then s 286 (s 284 (s 327 r)-1) else s 234 r.
Definition query_len (s:store) r:=if s 320 r=?5 then s 287 (s 284 (s 327 r)-1) else s 235 r.
Definition fits_body (s:store) r:=width_word s (s 322 r)<=?width_word s (s 325 r).
Definition oracle_columns s r ans:=query_tag s r=field ans 0 /\(field ans 0=2->query_addr s r=field ans 1 /\query_len s r=field ans 2).
Lemma indicator_value s i x:value s i (present x)=Nat.b2n (negb (value s i x=?0)).
Proof. unfold present;cbn [lit eq value calculate];destruct (value s i x=?0);reflexivity. Qed.
Lemma candidate_keep q s d:(d<288\/290<d)->forall j,semantics (candidate_fields q) s d j=s d j.
Proof. intro P;apply (PRAMRetain.outside 288 290);auto;unfold interval,candidate_fields;repeat constructor;cbn [PRAMRetain.target atrow port];lia. Qed.
Lemma candidate_read q s r:r<q->let z:=semantics (candidate_fields q) s in
 z 288 r=Nat.b2n (fits_body s r)*query_tag s r /\z 289 r=query_addr s r /\z 290 r=query_len s r.
Proof.
 intros R z;unfold z,candidate_fields;cbn [semantics];split;[|split].
 all: repeat first [rewrite at_self by lia|rewrite at_other by lia|rewrite product_value|rewrite le_word|rewrite evaluate_size|
    rewrite choose_value|rewrite tag_at_row|rewrite indicator_value|rewrite const_value|rewrite column_value|
    progress cbn [cell sub lit value calculate]].
 all: unfold fits_body,query_tag,query_addr,query_len;destruct (s 320 r=?5),(s 284 (s 327 r)=?0);
   cbn [negb Nat.b2n Nat.eqb];rewrite ?Nat.mul_1_l,?Nat.mul_0_l;reflexivity.
Qed.
Definition arguments q:=[atrow q 260 (half (cell 323));atrow q 261 (cell 289);atrow q 262 (cell 290)].
Definition tested q n:=candidate_fields q++arguments q++query q n 275.
Lemma test_keep q n s d:(d<235\/237<d<260\/262<d<275\/275<d<288\/290<d)->forall j,semantics (tested q n) s d j=s d j.
Proof. intros P j;unfold tested;rewrite !semantics_cat,query_keep by lia;unfold arguments;cbn [semantics];rewrite !at_other,candidate_keep by lia;reflexivity. Qed.
Lemma test_metadata q n s r:r<q->let z:=semantics (tested q n) s in
 z 288 r=Nat.b2n (fits_body s r)*query_tag s r /\z 289 r=query_addr s r /\z 290 r=query_len s r.
Proof. intros R z;unfold z,tested;rewrite !semantics_cat;unfold arguments;cbn [semantics];rewrite !query_keep,!at_other by lia;apply candidate_read,R. Qed.
Lemma test_probe q w text s r:r<q->fits w text->word_bank w text s->query_len s r<=length text->
 semantics (tested q (length text)) s 275 r=Nat.b2n (same_range w text (s 323 r/2) (query_addr s r) (query_len s r)).
Proof.
 intros R Fit Bank Len;set (p:=semantics (candidate_fields q) s);set (u:=semantics (arguments q) p);
 assert (Old:forall d,d<260\/262<d->forall j,u d j=p d j) by (intros;unfold u,arguments;cbn [semantics];rewrite !at_other by lia;reflexivity).
 assert (P:forall d,d<288\/290<d->forall j,p d j=s d j) by (intros;apply candidate_keep;lia).
 destruct (candidate_read q s r R) as [_ [A L]];fold p in A,L;
 assert (Read:u 260 r=s 323 r/2 /\u 261 r=query_addr s r /\u 262 r=query_len s r) by
  (unfold u,arguments;cbn [semantics];split;[|split];
   repeat first [rewrite at_self by lia|rewrite at_other by lia|progress cbn [cell value]];
   first [apply A|apply L|rewrite (P 323 ltac:(lia));reflexivity]).
 destruct Read as [X [Y Z]];assert (K:word_bank w text u) by (apply (bank_trans w text s u);auto;intros;rewrite Old,P by lia;reflexivity).
 unfold tested;rewrite !semantics_cat;fold p u;rewrite (query_exact _ _ _ _ _ _ R Fit K ltac:(rewrite Z;exact Len)),X,Y,Z;reflexivity.
Qed.
Lemma apply_split q n:apply_jobs q n=tested q n++
 [atrow q 275 (choose (has_tag 288 1) (lit 1) (mul (has_tag 288 2) (mul (eq (bsize (cell 323)) (cell 290)) (cell 275))))].
Proof. unfold apply_jobs,tested,arguments;now rewrite <-!app_assoc. Qed.
Lemma apply_after q n s r:r<q->let z:=semantics (tested q n) s in semantics (apply_jobs q n) s 275 r=
 if z 288 r=?1 then 1 else Nat.b2n (z 288 r=?2)*(Nat.b2n (width_word s (s 323 r)=?z 290 r)*z 275 r).
Proof. intros R z;rewrite apply_split,semantics_cat;cbn [semantics];fold z;
 rewrite at_self by auto;rewrite choose_value;cbn [mul eq value calculate];rewrite !tag_at_row,evaluate_size;cbn [cell lit value];
 rewrite (width_kept s z _ ltac:(intro;apply test_keep;lia)),(test_keep q n s 323 ltac:(lia));
 destruct (z 288 r=?1);reflexivity. Qed.
Lemma result_oversize q n s r:r<q->fits_body s r=false->semantics (apply_jobs q n) s 275 r=0.
Proof. intros R Z;rewrite apply_after by auto;destruct (test_metadata q n s r R) as [T _];rewrite T,Z;reflexivity. Qed.
Theorem result_app q w text s r answer:r<q->fits w text->word_bank w text s->fits_body s r=true->candidate_ok (length text) answer->oracle_columns s r answer->
 semantics (apply_jobs q (length text)) s 275 r=Nat.b2n (accepts_range w text answer (s 323 r/2) (width_word s (s 323 r))).
Proof. intros R Fit Bank Body Good [Tag Col];rewrite apply_after by exact R;destruct (test_metadata q (length text) s r R) as [T [Address Length]];
 rewrite T,Body,Tag,Length;cbn [Nat.b2n Nat.mul];rewrite Nat.add_0_r;destruct answer as [| |addr len];try reflexivity;
 destruct (Col eq_refl) as [A L];cbn [field] in A,L;rewrite (test_probe q w text s r R Fit Bank ltac:(rewrite L;cbn [candidate_ok] in Good;lia)),A,L;
 assert (Nonzero:0<len) by (cbn [candidate_ok] in Good;lia);destruct len as [|k];[lia|];cbn [same_range field Nat.eqb accepts_range Nat.b2n Nat.mul];
 destruct (width_word s (s 323 r)=?S k),(range_query w text (s 323 r/2) addr (S k));reflexivity.
Qed.
