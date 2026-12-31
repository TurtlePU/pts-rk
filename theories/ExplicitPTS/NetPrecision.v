From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector NetProgram.
From PTSrk.ExplicitPTS Require PRAMProgram PRAMState.
Import ListNotations.

Fixpoint literals e :=match e with PRAMProgram.Const n=>n|PRAMProgram.Lane|PRAMProgram.Var _=>0
  |PRAMProgram.Half a|PRAMProgram.ReadAt _ a=>literals a|PRAMProgram.Calc _ a b=>Nat.max (literals a)(literals b)
  |PRAMProgram.Select c a b=>Nat.max(literals c)(Nat.max(literals a)(literals b)) end.
Fixpoint factor e:=match e with PRAMProgram.Const _|PRAMProgram.Lane|PRAMProgram.Var _=>1
  |PRAMProgram.Half a|PRAMProgram.ReadAt _ a=>factor a
  |PRAMProgram.Calc op a b=>match op with PRAMProgram.Plus|PRAMProgram.Times=>factor a+factor b
    |_=>Nat.max (factor a)(factor b) end
  |PRAMProgram.Select c a b=>Nat.max (factor c)(Nat.max(factor a)(factor b)) end.
Fixpoint constants p:=match p with PRAMProgram.Publish a b=>Nat.max(literals a)(literals b)
  |PRAMProgram.Assign _ e p=>Nat.max(literals e)(constants p)|PRAMProgram.Branch c a b=>Nat.max(literals c)(Nat.max(constants a)(constants b)) end.
Fixpoint expansion p:=match p with PRAMProgram.Publish a b=>Nat.max(factor a)(factor b)
  |PRAMProgram.Assign _ e p=>factor e*expansion p|PRAMProgram.Branch c a b=>Nat.max(factor c)(Nat.max(expansion a)(expansion b)) end.
Lemma positive_factor e :0<factor e.
Proof. induction e;cbn [factor];try lia;destruct op;lia. Qed.
Lemma positive_expansion p :0<expansion p.
Proof. induction p;cbn [expansion];try pose proof(positive_factor address);try pose proof(positive_factor e);try pose proof(positive_factor c);nia. Qed.
Lemma expr_weaken m i rho e w u :w<=u->expr_width w m i rho e->expr_width u m i rho e.
Proof. intros W;assert (2^w<=2^u) by (apply Nat.pow_le_mono_r;lia);induction e;cbn [expr_width];intuition lia. Qed.
Lemma prog_weaken m i p :forall rho w u,w<=u ->program_width w m i rho p ->program_width u m i rho p.
Proof. induction p;intros r0 w u H;cbn [program_width];intuition eauto using expr_weaken. Qed.
Lemma expr_value_bound m i rho e w :expr_width w m i rho e->PRAMProgram.eval m i rho e<2^w.
Proof. destruct e;cbn [expr_width];tauto. Qed.
Lemma calc_bound op x y a b:1<=a->1<=b->x<2^a->y<2^b->
  PRAMProgram.calculate op x y<2^(match op with PRAMProgram.Plus|PRAMProgram.Times=>a+b|_=>Nat.max a b end).
Proof. intros A B X Y;assert (P:2<=2^a) by (change(2^1<=2^a);apply Nat.pow_le_mono_r;lia).
  assert (Q:2<=2^b) by (change(2^1<=2^b);apply Nat.pow_le_mono_r;lia).
  assert (R:2^a<=2^Nat.max a b) by (apply Nat.pow_le_mono_r;lia).
  destruct op;cbn [PRAMProgram.calculate];rewrite ?Nat.pow_add_r;try nia;
    destruct (_ <? _) || destruct (_ =? _) || destruct(Nat.testbit _ _);cbn;lia.
Qed.
Definition mem_bound b (m:PRAMProgram.memory):=forall s i,m s i<2^b.
Definition regs_bound b (r:PRAMProgram.registers):=forall j,r j<2^b.
Ltac bigger := apply Nat.mul_le_mono_r;lia.
Lemma max_dist a x y :Nat.max x y*a=Nat.max(x*a)(y*a).
Proof. destruct(Nat.le_ge_cases x y);[rewrite Nat.max_r, Nat.max_r by (auto using Nat.mul_le_mono_r)|rewrite Nat.max_l,Nat.max_l by (auto using Nat.mul_le_mono_r)];reflexivity. Qed.
Lemma expression_bound e b m i rho :0<b->i<2^b->mem_bound b m->regs_bound b rho->literals e<2^b ->expr_width(factor e*b)m i rho e.
Proof.
  intros Pos I M R;induction e as [n| |r|e IH|s e IH|op a A c C|d D a A c C];intro L;cbn [literals factor] in L|-*;cbn [expr_width PRAMProgram.eval].
  - replace (1*b) with b by lia;auto.
  - replace (1*b) with b by lia;auto.
  - replace (1*b) with b by lia;auto.
  - specialize(IH L);pose proof(expr_value_bound _ _ _ _ _ IH) as V;split;[apply Nat.le_lt_trans with(PRAMProgram.eval m i rho e);[apply Nat.Div0.div_le_upper_bound;lia|exact V]|exact IH].
  - specialize(IH L);split;[|exact IH]. eapply Nat.lt_le_trans;[apply M|apply Nat.pow_le_mono_r;[lia|pose proof(positive_factor e);nia]].
  - specialize(A ltac:(lia));specialize(C ltac:(lia));pose proof(positive_factor a);pose proof(positive_factor c).
    pose proof(calc_bound op _ _ (factor a*b)(factor c*b) ltac:(nia) ltac:(nia) (expr_value_bound _ _ _ _ _ A) (expr_value_bound _ _ _ _ _ C)) as V.
    split;[destruct op;rewrite ?Nat.mul_add_distr_r,?max_dist;exact V|split;[eapply expr_weaken;[|exact A]|eapply expr_weaken;[|exact C]];destruct op;bigger].
  - specialize(D ltac:(lia));specialize(A ltac:(lia));specialize(C ltac:(lia)). split.
    + destruct (_=?0);eapply expr_value_bound;[eapply expr_weaken;[|exact C]|eapply expr_weaken;[|exact A]];bigger.
    + split;[eapply expr_weaken;[|exact D];bigger|split;[eapply expr_weaken;[|exact A]|eapply expr_weaken;[|exact C]];bigger].
Qed.
Lemma program_bound p m i :forall b rho,0<b->i<2^b->mem_bound b m->regs_bound b rho->constants p<2^b ->program_width(expansion p*b)m i rho p.
Proof.
  induction p as [a c|r e p IH|e a A c C];intros b rho P I M R L;cbn [constants] in L;cbn [expansion program_width].
  - split;[eapply expr_weaken with(w:=factor a*b)|eapply expr_weaken with(w:=factor c*b)];first [bigger|apply expression_bound;auto;lia].
  - set (d:=factor e*b);pose proof(positive_factor e);pose proof(positive_expansion p).
    assert (D:b<=d) by (unfold d;nia);assert (W:2^b<=2^d) by (apply Nat.pow_le_mono_r;lia).
    assert (X:expr_width d m i rho e) by (apply expression_bound;auto;lia). split.
    + eapply expr_weaken;[|exact X];unfold d;nia.
    + replace (factor e*expansion p*b) with (expansion p*d) by (unfold d;nia);apply IH;try lia.
      * intros src j;specialize(M src j);lia.
      * intros j;specialize(R j);pose proof(expr_value_bound _ _ _ _ _ X);destruct r,j;cbn [PRAMProgram.setreg];lia.
  - split;[eapply expr_weaken with(w:=factor e*b);[bigger|apply expression_bound;auto;lia]|split;[eapply prog_weaken with(w:=expansion a*b);[bigger|apply A;auto;lia]|eapply prog_weaken with(w:=expansion c*b);[bigger|apply C;auto;lia]]].
Qed.
Lemma published_bound p m i :forall rho w,program_width w m i rho p -> fst(PRAMProgram.execute m i rho p)<2^w /\snd(PRAMProgram.execute m i rho p)<2^w.
Proof. induction p;intros r0 w H;cbn [program_width] in H;cbn [PRAMProgram.execute];[split;apply expr_value_bound;apply H|apply IHp,H|destruct (_=?0);[apply IHp2,H|apply IHp1,H]]. Qed.
Definition store_bound b (m:PRAMState.store):=forall p i,m p i<2^b.
Lemma memory_bound b m c : store_bound b m->mem_bound b (PRAMState.incoming m c).
Proof. intros H [] i;apply H. Qed.
Lemma transition_bound b (m:PRAMState.store) c :store_bound b m->(forall i,i<PRAMState.width c->program_width b (PRAMState.incoming m c) i PRAMProgram.initialized (PRAMState.lane_program c))->
  store_bound b (PRAMState.transition c m).
Proof. intros M P p i;unfold PRAMState.transition,PRAMState.barrier;destruct (_=?_);[|apply M]. destruct(find _ _) as [j|] eqn:E.
  - apply find_some in E as [J _];apply in_seq in J;apply published_bound,P;lia.
  - pose proof(Nat.pow_nonzero 2 b ltac:(lia));lia. Qed.
