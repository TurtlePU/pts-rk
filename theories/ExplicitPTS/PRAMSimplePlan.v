From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMStepMark PRAMArrows PRAMMarkIndex
 PRAMWordViews PRAMSourceCode PRAMHeads PRAMDescriptors PRAMRangePort PRAMProbeLevels PRAMFormParts PRAMOrdinaryRows.
Import ListNotations.

Definition source_virtual (s:store) r:=s 321 r=?2.
Definition target_virtual (s:store) r:=negb (s 324 r=?0).
Definition divided s r:=source_virtual s r||target_virtual s r.
Definition head_value (s:store) r:=value s r rank_head.
Definition primary (s:store) r:=if s 321 r=?5 then 2*(head_value s r-1)+1 else s 322 r.
Definition available (s:store) r:=negb (s 321 r=?0) && (negb (s 321 r=?5)||negb (head_value s r=?0)).
Definition allowed_pair s r:=available s r && (negb (divided s r) ||
 ((source_virtual s r||(read_word s (primary s r) 0=?3)) && (target_virtual s r||(read_word s (s 325 r) 0=?3)))).
Lemma present_word s i x:value s i (present x)=Nat.b2n (negb (value s i x=?0)).
Proof. unfold present;cbn [lit eq value calculate];destruct (value s i x=?0);reflexivity. Qed.
Lemma scalar_value s i e:value s i (scalar_at e)=read_word s (value s i e) 0.
Proof. unfold scalar_at;apply evaluate_word. Qed.
Lemma setup_keeps q s d:(d<267\/274<d)->forall j,semantics (setup q) s d j=s d j.
Proof. intros P;apply (PRAMRetain.outside 267 274);auto;unfold interval,setup;repeat constructor;cbn [PRAMRetain.target atrow port];lia. Qed.
Lemma product_value s i e f:value s i (mul e f)=value s i e*value s i f. Proof. reflexivity. Qed.
Lemma eql_value s i e f:value s i (eq e f)=Nat.b2n (value s i e=?value s i f). Proof. reflexivity. Qed.
Lemma column_value s i d:value s i (cell d)=s d i. Proof. reflexivity. Qed.
Lemma const_value s i v:value s i (lit v)=v. Proof. reflexivity. Qed.
Local Opaque scalar_at.
Lemma setup_values q s r:r<q->let z:=semantics (setup q) s in z 274 r=head_value s r /\z 269 r=primary s r /\
 z 270 r=Nat.b2n (source_virtual s r)+s 324 r /\z 267 r=Nat.b2n (allowed_pair s r).
Proof.
 intros R z;set (p:=step (atrow q 274 rank_head) s);
 set (u:=step (atrow q 269 (choose (has_tag 321 5) (add (mul (lit 2) (sub (cell 274) (lit 1))) (lit 1)) (cell 322))) p);
 set (v:=step (atrow q 270 (add (has_tag 321 2) (cell 324))) u);
 assert (H:p 274 r=head_value s r) by (unfold p;apply at_self,R).
 assert (U:u 269 r=primary s r).
 { unfold u;rewrite at_self,choose_value,tag_at_row by auto;cbn [add mul sub cell lit value calculate];rewrite H;
   unfold primary,p;rewrite !at_other by lia;destruct (s 321 r=?5);reflexivity. }
 assert (S:v 270 r=Nat.b2n (source_virtual s r)+s 324 r).
 { unfold v;rewrite at_self by auto;cbn [add value calculate];rewrite tag_at_row;cbn [cell value];unfold u,p;rewrite !at_other by lia;reflexivity. }
 assert (K:forall d,d<>269->d<>270->d<>274->forall j,v d j=s d j) by (intros;unfold v,u,p;rewrite !at_other by lia;reflexivity).
 assert (VU:v 269 r=primary s r) by (unfold v;rewrite at_other by lia;exact U).
 assert (VH:v 274 r=head_value s r) by (unfold v,u;rewrite !at_other by lia;exact H).
 unfold z,setup;cbn [semantics];fold p u v;rewrite !at_other by lia;split;[exact VH|];split;[exact VU|];split;[exact S|];
 rewrite at_self by auto;
 repeat first [rewrite product_value|rewrite choose_value|rewrite present_word|rewrite tag_at_row|rewrite eql_value|
               rewrite scalar_value|rewrite const_value|rewrite column_value];
 rewrite VH,VU,S,(K 321 ltac:(lia) ltac:(lia) ltac:(lia)),(K 324 ltac:(lia) ltac:(lia) ltac:(lia)),(K 325 ltac:(lia) ltac:(lia) ltac:(lia));
 rewrite (word_kept s v (primary s r) 0 ltac:(intro;apply K;lia)),
   (word_kept s v (s 325 r) 0 ltac:(intro;apply K;lia));
 unfold allowed_pair,available,divided,target_virtual,source_virtual;
 destruct (s 321 r=?0),(s 321 r=?2),(s 321 r=?5),(head_value s r=?0),(s 324 r),
 (read_word s (primary s r) 0=?3),(read_word s (s 325 r) 0=?3);reflexivity.
Qed.
Definition left_code (s:store) (split virtual:bool) x:=if split then if virtual then x else lchild x else x.
Definition right_code (s:store) (virtual:bool) x y:=if virtual then y else rchild s x.
Lemma child_left_word s i e:value s i (left_child e)=lchild (value s i e).
Proof. reflexivity. Qed.
Lemma child_right_word s i e:value s i (right_child e)=rchild s (value s i e).
Proof. reflexivity. Qed.
Lemma left_ports q s r:r<q->let split:=negb (s 270 r=?0) in let vs:=s 321 r=?2 in let vt:=negb (s 324 r=?0) in let z:=semantics (left_inputs q) s in
 z 265 r=left_code s split vs (s 269 r) /\z 266 r=left_code s split vt (s 325 r).
Proof. intros R split vs vt z;unfold z,left_inputs;cbn [semantics];rewrite !at_other,!at_self by lia;rewrite !choose_value,!tag_at_row,!child_left_word;
 cbn [cell value];rewrite !at_other by lia;unfold left_code,split,vs,vt;destruct (s 270 r=?0),(s 321 r=?2),(s 324 r=?0);auto. Qed.
Lemma right_ports q s r:r<q->let z:=semantics (right_inputs q) s in
 z 265 r=right_code s (s 321 r=?2) (s 269 r) (s 323 r) /\z 266 r=right_code s (negb (s 324 r=?0)) (s 325 r) (s 326 r).
Proof. intros R z;unfold z,right_inputs;cbn [semantics];rewrite !at_other,!at_self by lia;rewrite !choose_value,!tag_at_row,!child_right_word;
 cbn [cell value];rewrite !at_other by lia;unfold right_code,rchild;rewrite !at_other by lia;destruct (s 321 r=?2),(s 324 r=?0);auto. Qed.
