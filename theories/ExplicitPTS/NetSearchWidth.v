From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector NetProgram NetPrecision PRAMProgram RangeMachine.
Definition capped L (r:registers):=forall x,r x<=L.
Lemma set_capped L r j x:capped L r->x<=L->capped L(setreg j x r).
Proof. intros C X s;destruct j,s;cbn [setreg];auto. Qed.
Lemma cap_up n k r:n<=k->capped n r->capped k r.
Proof. unfold capped;intros L R i;specialize(R i);lia. Qed.
Lemma half_below n:n/2<=n. Proof. apply Nat.div_le_upper_bound;lia. Qed.
Lemma midpoint_cap lo hi L:lo<=L->hi<=L->lo+(hi-lo)/2<=L.
Proof. intros A B;pose proof(half_below(hi-lo));lia. Qed.
Lemma bool_bound (b:bool):Nat.b2n b<=1. Proof. destruct b;cbn;lia. Qed.
Definition small_mem L (m:source->nat->nat):=forall s i,m s i<=L.
Definition mid:=plusE(Var LowReg)(Half(minusE(Var HighReg)(Var LowReg))).
Definition pivot:=ltE(ReadAt RightBank(Var MidReg))(Var KeyReg).
Definition low:=Select(Var PivotReg)(plusE(Var MidReg)(Const 1))(Var LowReg).
Definition high:=Select(Var PivotReg)(Var HighReg)(Var MidReg).
Lemma mid_width L w m i r:capped L r->L<2^w->expr_width w m i r mid /\eval m i r mid<=L.
Proof. intros C W;pose proof(C LowReg);pose proof(C HighReg);pose proof(midpoint_cap (r LowReg)(r HighReg)L ltac:(lia)ltac:(lia));
 cbn [mid expr_width plusE minusE eval calculate];pose proof(half_below(r HighReg-r LowReg));repeat split;lia. Qed.
Lemma pivot_width L w m i r:small_mem L m->capped L r->1<=L->L<2^w->expr_width w m i r pivot /\eval m i r pivot<=L.
Proof. intros M C One W;pose proof(C MidReg);pose proof(C KeyReg);pose proof(M RightBank(r MidReg));
 cbn [pivot ltE expr_width eval calculate];pose proof(bool_bound(m RightBank(r MidReg)<? r KeyReg));repeat split;lia. Qed.
Lemma low_width L w m i r:capped L r->L+1<2^w->expr_width w m i r low /\eval m i r low<=L+1.
Proof. intros C W;pose proof(C MidReg);pose proof(C LowReg);pose proof(C PivotReg);cbn [low expr_width eval calculate plusE];
 destruct(r PivotReg=?0);repeat split;lia. Qed.
Lemma high_width L w m i r:capped L r->L<2^w->expr_width w m i r high /\eval m i r high<=L.
Proof. intros C W;pose proof(C MidReg);pose proof(C HighReg);pose proof(C PivotReg);cbn [high expr_width eval calculate];
 destruct(r PivotReg=?0);repeat split;lia. Qed.
Theorem search_bits k w m i:forall L r,1<=L->small_mem L m->i<=L->capped L r->L+k+1<2^w->program_width w m i r(search k).
Proof. induction k as [|k IH];intros L r One Mem I R Wide.
 - cbn [search program_width expr_width eval];pose proof(R LowReg);intuition lia.
 - change(expr_width w m i r(ltE(Var LowReg)(Var HighReg)) /\program_width w m i r(Assign MidReg mid(Assign PivotReg pivot(Assign LowReg low(Assign HighReg high(search k))))) /\
   program_width w m i r(Publish Lane(Var LowReg))).
   pose proof(R LowReg)as Lo;pose proof(R HighReg)as Hi;split.
   + cbn [ltE expr_width eval calculate];pose proof(bool_bound(r LowReg<?r HighReg));intuition lia.
   + split;[|cbn [program_width expr_width eval];intuition lia].
     cbn [program_width];destruct(mid_width L w m i r R ltac:(lia))as [Mid M];split;[exact Mid|].
     set(r1:=setreg MidReg(eval m i r mid)r);assert(R1:capped L r1)by(apply set_capped;assumption).
     destruct(pivot_width L w m i r1 Mem R1 One ltac:(lia))as [Pivot P];split;[exact Pivot|].
     set(r2:=setreg PivotReg(eval m i r1 pivot)r1);assert(R2:capped L r2)by(apply set_capped;assumption).
     destruct(low_width L w m i r2 R2 ltac:(lia))as [Low A];split;[exact Low|].
     set(r3:=setreg LowReg(eval m i r2 low)r2);assert(R3:capped (S L) r3)by(apply set_capped;[eapply cap_up;[|exact R2];lia|lia]).
     destruct(high_width (S L) w m i r3 R3 ltac:(lia))as [High B];split;[exact High|].
     apply(IH(S L));[lia|intros s j;specialize(Mem s j);lia|lia|now apply set_capped|lia]. Qed.
Theorem bounds_bits q n k src sorted dst m i w L:1<=L->n<=L->i<=L->small_mem L m->L+k+1<2^w->
 program_width w m i initialized(PRAMState.lane_program(bounds q n k src sorted dst)).
Proof. intros One N I M W;cbn [bounds PRAMState.lane_program program_width expr_width eval].
 pose proof(M LeftBank i)as B;split;[intuition lia|split;[intuition lia|split;[intuition lia|]]].
 apply (search_bits k w m i L);try assumption;repeat apply set_capped;try lia;intros j;unfold initialized;lia. Qed.
