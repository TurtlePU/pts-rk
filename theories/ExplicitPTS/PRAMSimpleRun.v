From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMOperands PRAMRectExact PRAMViews PRAMChecks PRAMPieces PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMMatrix PRAMRetain PRAMWords PRAMWordEval PRAMAtomic PRAMAtomicRun PRAMBaseData PRAMStepMark PRAMArrows PRAMMarkIndex
 PRAMWordViews PRAMSourceCode PRAMHeads PRAMDescriptors PRAMRangePort PRAMProbeLevels PRAMFormParts PRAMOrdinaryRows PRAMSimplePlan.
Import ListNotations.

Definition query_pair text s l r ans:=forall a b,physical text s l a->physical text s r b->(ans=1<->a=b).
Lemma inputs_retained (side:bool) q s d:d<>265->d<>266->forall j,semantics ((if side then left_inputs else right_inputs) q) s d j=s d j.
Proof. destruct side;intros D E j;cbn [left_inputs right_inputs semantics];now rewrite !at_other by lia. Qed.
Lemma cut_word v a:negb (Nat.b2n v+a=?0)=v||negb (a=?0).
Proof. destruct v,a;reflexivity. Qed.
Theorem simple_reads q w text s r:r<q->0<length text->PRAMNames.fits w text->word_bank w text s->
 let z:=semantics (simple_requests q (length text)) s in let split:=divided s r in let vs:=source_virtual s r in let vt:=target_virtual s r in
 let x:=primary s r in let y:=s 325 r in
 z 274 r=head_value s r /\exists left right,binary left /\binary right /\
 z 273 r=Nat.b2n (allowed_pair s r)*(left*(if split then right else 1)) /\
 query_pair text s (left_code s split vs x) (left_code s split vt y) left /\
 query_pair text s (right_code s vs x (s 323 r)) (right_code s vt y (s 326 r)) right.
Proof.
 intros R Nonempty Fits Table z split vs vt x y;set (n:=length text);set (p:=semantics (setup q) s);set (u:=semantics (left_inputs q) p);
 set (v:=semantics (atomic q n 271) u);set (a:=semantics (right_inputs q) v);set (b:=semantics (atomic q n 272) a).
 assert (P:forall d,d<267\/274<d->forall j,p d j=s d j) by (intros;apply setup_keeps;lia).
 assert (U:forall d,d<>265->d<>266->forall j,u d j=p d j) by (intros;apply (inputs_retained true);auto).
 assert (V:forall d,d<235\/237<d<260\/263<d->d<>271->forall j,v d j=u d j) by (intros;apply atomic_kept;auto).
 assert (A:forall d,d<>265->d<>266->forall j,a d j=v d j) by (intros;apply (inputs_retained false);auto).
 assert (B:forall d,d<235\/237<d<260\/263<d->d<>272->forall j,b d j=a d j) by (intros;apply atomic_kept;auto).
 assert (Old:forall d,d<235\/274<d->forall j,b d j=s d j) by (intros;rewrite B,A,V,U,P by lia;reflexivity).
 assert (Up:forall d,d<265\/274<d->forall j,u d j=s d j) by (intros;rewrite U,P by lia;reflexivity).
 assert (Ap:forall d,d<235\/274<d->forall j,a d j=s d j) by (intros;rewrite A,V,Up by lia;reflexivity).
 destruct (setup_values q s r R) as [Head [Pri [Gate Guard]]];fold p x vs in Head,Pri,Gate,Guard.
 assert (Cut:negb (p 270 r=?0)=split) by (rewrite Gate,cut_word;reflexivity).
 assert (VU:forall d,d=267\/d=269\/d=270\/d=274->forall j,v d j=p d j) by (intros;rewrite V,U by lia;reflexivity).
 assert (BC:forall d,d=267\/d=269\/d=270\/d=274->forall j,b d j=p d j) by (intros;rewrite B,A,VU by lia;reflexivity).
 destruct (left_ports q p r R) as [L1 L2];fold u in L1,L2;rewrite Cut in L1,L2;rewrite (P 321),Pri in L1 by lia;rewrite (P 324),(P 325) in L2 by lia;fold vs vt y in L1,L2.
 destruct (right_ports q v r R) as [R1 R2];fold a in R1,R2;rewrite (VU 269),Pri in R1 by auto;
 assert (V0:forall d,d<235\/274<d->forall j,v d j=s d j) by (intros;rewrite V,Up by lia;reflexivity).
 rewrite !V0 in R1,R2 by lia;fold vs vt y in R1,R2;
 assert (Right:forall flag x y,right_code v flag x y=right_code s flag x y) by (intros [];intros;[reflexivity|unfold right_code,rchild;now rewrite V0 by lia]);
 rewrite Right in R1,R2;rewrite (V0 326 ltac:(lia)) in R2;
 assert (BU:word_bank w text u) by (apply (bank_trans w text s u);auto;intros;apply Up;lia).
 assert (BA:word_bank w text a) by (apply (bank_trans w text s a);auto;intros;apply Ap;lia).
 assert (Z:z=step (atrow q 273 (mul (cell 267) (mul (cell 271) (choose (cell 270) (cell 272) (lit 1))))) b) by (unfold z,simple_requests;now rewrite !semantics_cat).
 rewrite Z;split;[rewrite at_other,BC by lia;exact Head|];exists (v 271 r),(b 272 r);
 split;[apply atomic_bin,R|];split;[apply atomic_bin,R|];split.
 - rewrite at_self by auto;cbn [mul value calculate];rewrite choose_value;cbn [cell lit value];rewrite (BC 267),(BC 270),Guard,(B 271),(A 271) by lia;
   destruct (p 270 r=?0),split;cbn [negb] in Cut;congruence.
 - split.
   + intros l t X Y;apply (atomic_correct q w text 271 u r l t R Nonempty Fits BU);
     [rewrite L1|rewrite L2];eapply physical_trans;[intro;apply Up;lia|exact X|intro;apply Up;lia|exact Y].
   + intros l t X Y;apply (atomic_correct q w text 272 a r l t R Nonempty Fits BA);
     [rewrite R1|rewrite R2];eapply physical_trans;[intro;apply Ap;lia|exact X|intro;apply Ap;lia|exact Y].
Qed.
