From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMInline PRAMInlineProgram PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMRagged PRAMPieces PRAMPattern PRAMRows
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRetain PRAMOpenEmit PRAMOpenResult
 PRAMStepCells PRAMProbeLevels PRAMRangePort PRAMArrows PRAMPackedOpen.
Import ListNotations.

Definition select_step (m:bool) (s:store) i:=(s 1 i=?opcode_step)&&(if m then (2<=?i)&&(i<?s 2 2) else true).
Lemma active_word m s i:value s i (active m)=Nat.b2n (select_step m s i).
Proof. unfold active,select_step;destruct m;cbn [mul eq lt cell lit value calculate];[rewrite le_word;cbn [lit value]|];
 destruct (s 1 i=?opcode_step),(2<=?i),(i<?s 2 2);reflexivity. Qed.
Lemma gate_word m s i k:s 252 i=k->value s i (gate m)=Nat.b2n
 (select_step m s i && (S (s 3 i)<?s 98 (1+s 40 i)) && (s 96 (1+s 40 i+s 3 i)=?11) &&
 (s 96 (S (1+s 40 i+s 3 i))=?7) && (s 3 i+k<=?s 98 (S i))).
Proof. intro K;unfold gate;cbn [mul value calculate];rewrite active_word,le_word;
 cbn [source target shift marked next lt eq add lit cell value calculate];rewrite K,!Nat.add_1_r;
 change (1+s 40 i) with (S (s 40 i));destruct (select_step m s i),(S (s 3 i)<?s 98 (S (s 40 i))),
 (s 96 (S (s 40 i)+s 3 i)=?11),(s 96 (S (S (s 40 i)+s 3 i))=?7),(s 3 i+k<=?s 98 (S i));reflexivity. Qed.
Definition located (s:store) r (v:step_info):=
 s 252 r=suffix v /\s 253 r=gap v /\s 254 r=Nat.b2n (clear v) /\s 222 r=body v /\
 s 233 r=s 98 (body v) /\s 234 r=arg v /\s 235 r=s 98 (arg v) /\s 223 r=following v+offset v /\
 s 217 r=Nat.b2n (clear v)*gap v.
Lemma locate_keep q mode s p:(p<217\/254<p)->forall i,semantics (locate q mode) s p i=s p i.
Proof. intros P;apply (PRAMRetain.outside 217 254);auto;unfold interval,locate;repeat constructor;cbn [PRAMRetain.target atrow port];lia. Qed.
Ltac getcell:=repeat first [rewrite at_other by lia|rewrite at_self by lia|progress cbn [value cell source target shift marked next right tail middle lit sub add mul calculate]].
Lemma locate_row q m s i:i<q->located (semantics (locate q m) s) i (information m s i).
Proof.
 intro I;set (p:=step (atrow q 252 tail) s);set (u:=step (atrow q 253 middle) p);
 assert (Keep:forall k,k<>252->k<>253->forall j,u k j=s k j) by (intros;unfold u,p;rewrite !at_other by lia;reflexivity).
 assert (After:forall j,select_step m u j=select_step m s j) by (intro j;unfold select_step;rewrite !Keep by lia;reflexivity).
 set (v:=information m s i).
 assert (Tail:u 252 i=suffix v) by (unfold u,p,v,information;cbn [suffix];getcell;rewrite !Nat.add_1_r;reflexivity).
 assert (Gate:value u i (gate m)=Nat.b2n (clear v)).
 { rewrite (gate_word m u i (suffix v) Tail),!Keep,After by lia;unfold v,information,select_step;reflexivity. }
 unfold located;unfold locate;cbn [semantics];fold p u;repeat split;getcell;rewrite ?Gate;
 unfold u,p,v,information;cbn [body arg following offset gap suffix clear];getcell;rewrite ?Nat.add_1_r;try reflexivity.
Qed.
Lemma fringe_keep q n s p:p<235\/237<p<255\/256<p<260\/262<p->forall j,semantics (fringes q n) s p j=s p j.
Proof. intros P j;unfold fringes;rewrite !semantics_cat,query_keep by lia;unfold back;cbn [semantics];rewrite !at_other,query_keep by lia;
 unfold front;cbn [semantics];rewrite !at_other by lia;reflexivity. Qed.
Lemma fringe_values q w text s r:r<q->PRAMNames.fits w text->word_bank w text s->
 s 3 r<=length text->s 252 r<=length text->
 let z:=semantics (fringes q (length text)) s in let src:=S (s 40 r) in let dst:=S r in let k:=s 3 r in
 z 255 r=Nat.b2n (same_range w text src dst k) /\
 z 256 r=Nat.b2n (same_range w text (src+k+s 98 (src+k)) (s 223 r+s 253 r) (s 252 r)).
Proof.
 intros R F Bank K Len z src dst k;set (p:=semantics (front q) s);set (u:=semantics (query q (length text) 255) p);
 set (v:=semantics (back q) u);assert (Z:z=semantics (query q (length text) 256) v) by (unfold z,fringes;now rewrite !semantics_cat).
 assert (P:forall d,d<260\/262<d->forall j,p d j=s d j) by (intros;unfold p,front;cbn [semantics];now rewrite !at_other by lia).
 assert (U:forall d,d<235\/237<d<255\/255<d<260\/262<d->forall j,u d j=s d j) by (intros;unfold u;rewrite query_keep,P by lia;reflexivity).
 assert (V:forall d,d<260\/262<d->forall j,v d j=u d j) by (intros;unfold v,back;cbn [semantics];now rewrite !at_other by lia).
 assert (Fields:p 260 r=src /\p 261 r=dst /\p 262 r=k) by (unfold p,front,src,dst,k;cbn [semantics];getcell;rewrite !Nat.add_1_r;auto).
 assert (Rear:v 260 r=src+k+s 98 (src+k) /\v 261 r=s 223 r+s 253 r /\v 262 r=s 252 r) by
  (unfold v,back,src,k;cbn [semantics];getcell;rewrite !U,!Nat.add_1_r by lia;auto).
 destruct Fields as [Base [Goal Pos]];destruct Rear as [Left [Right Tail]];
 assert (Bp:word_bank w text p) by (destruct Bank as [X Y];split;intros;rewrite P by lia;auto).
 assert (Bv:word_bank w text v) by (destruct Bank as [X Y];split;intros;rewrite V,U by lia;auto).
 rewrite Z;split.
 - rewrite query_keep,V by lia;unfold u;rewrite (query_exact _ _ _ _ _ _ R F Bp ltac:(rewrite Pos;exact K)),Base,Goal,Pos;reflexivity.
 - rewrite (query_exact _ _ _ _ _ _ R F Bv ltac:(rewrite Tail;exact Len)),Left,Right,Tail;reflexivity.
Qed.
