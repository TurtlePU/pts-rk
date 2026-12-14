From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetBits NetVector RAMPortGraph CompactRecords.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest RadixOperandEvents.
From PTSrk.ExplicitPTS.research Require RadixOperandEventPorts RadixOperandTokenMachine.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module E:=RadixOperandEventPorts. Module M:=RadixOperandTokenMachine.
Definition nodes x:=CompactRecords.nodes(logical x).
Definition sizes(ps:list picked):=fold_right(fun p sum=>nodes(snd p)+sum)0 ps.
Fixpoint uniform w x:=match x with N0 _ v=>length v<=w|N1 _ v x=>length v<=w /\uniform w x
 |N2 _ v x y=>length v<=w /\uniform w x /\uniform w y|N3 _ v x y z=>length v<=w /\uniform w x /\uniform w y /\uniform w z
 |N4 _ v x y z t=>length v<=w /\uniform w x /\uniform w y /\uniform w z /\uniform w t end.
Lemma shape_width {A:Set} x w k:T.width_ok w(@drawing A x)->w<=k->uniform k x.
Proof. induction x;cbn [drawing];rewrite T.width_make;intros [L W] K;repeat match goal with F:Forall _ (_::_)|-_=>inversion F;subst;clear F end;
 cbn [uniform];repeat split;auto;lia. Qed.
Lemma selected_width x w:forall m ps,uniform w x->Forall(fun p=>uniform w(snd p))ps->Forall(fun p=>uniform w(snd p))(choose m x ps).
Proof. induction x;intros m ps L G;destruct m;cbn [choose ahead];try(constructor;assumption);cbn [uniform]in L;
 repeat match goal with H:_ /\ _|-_=>destruct H end;auto 8. Qed.
Lemma sizes_cons b x ps:sizes((b,x)::ps)=nodes x+sizes ps. Proof. reflexivity. Qed.
Lemma selected_nodes x:forall m ps,sizes(choose m x ps)<=nodes x+sizes ps.
Proof. induction x;intros m ps;destruct m;cbn [choose ahead];try rewrite sizes_cons;try lia;
 repeat match goal with IH:forall m ps,sizes(choose m ?x ps)<=_ |- context[choose ?m ?x ?ps]=>let H:=fresh in pose proof(IH m ps)as H;clear IH end;
 unfold nodes in *;cbn [logical CompactRecords.nodes]in *;lia. Qed.
Lemma raw_cost x b:E.fee b x+1<=4*nodes x.
Proof. induction x;cbn [E.fee nodes logical CompactRecords.nodes];try destruct(binding b(operator s));unfold nodes in *;cbn [logical CompactRecords.nodes]in *;lia. Qed.
Lemma batch_cost ps:E.fees ps<=1+5*sizes ps.
Proof. induction ps as [|[b x] ps IH];[reflexivity|];rewrite sizes_cons;cbn [E.fees];pose proof(raw_cost x b);unfold nodes in *;destruct(logical x);cbn [CompactRecords.nodes]in *;lia. Qed.
Lemma event_count x:forall b es,length(emit b x es)<=3*nodes x+length es.
Proof. induction x;intros b es;cbn [emit];try solve[cbn [length nodes logical CompactRecords.nodes];lia].
 destruct(binding b(operator s));cbn [length];specialize(IHx1 b(Atom(Operator(operator s))v::es));
 [specialize(IHx2 b(Move true::emit b x1(Atom(Operator(operator s))v::es)))|
 specialize(IHx2 b(emit b x1(Atom(Operator(operator s))v::es)))];unfold nodes in *;cbn [length logical CompactRecords.nodes]in *;lia. Qed.
Lemma forest_count ps:forall es,length(forest ps es)<=3*sizes ps+length es.
Proof. induction ps as [|[b x]ps IH];intro es;[reflexivity|cbn [forest];rewrite sizes_cons;specialize(IH(emit b x es));pose proof(event_count x b es);lia]. Qed.
Lemma guarded w x:uniform w x->forall b k es,k+nodes x<2^w->M.safe w es k->M.safe w(emit b x es)k.
Proof. induction x;cbn [uniform emit];intros U b k es Size OK;try assumption;[cbn [M.safe];auto|].
 destruct U as [U [U1 U2]];unfold nodes in *;cbn [logical CompactRecords.nodes]in Size.
 destruct(binding b(operator s)).
 - cbn [M.safe];split;[lia|];apply IHx2;[assumption|lia|];cbn [M.safe Nat.pred];split;[lia|].
   apply IHx1;[assumption|lia|cbn [M.safe];auto].
 - apply IHx2;[assumption|lia|];apply IHx1;[assumption|lia|cbn [M.safe];auto].
Qed.
Lemma forest_guarded w ps:Forall(fun p=>uniform w(snd p))ps->forall es,sizes ps<2^w->M.safe w es 0->M.safe w(forest ps es)0.
Proof. induction 1 as [|[b x]ps U Us IH];intros es Bound OK;[exact OK|];cbn [forest];rewrite sizes_cons in Bound;apply IH;[lia|apply guarded;auto;lia]. Qed.
Lemma regular_selection ps ts:Forall2 meaning ps ts->Forall(fun p=>E.regular(snd p))ps.
Proof. induction 1;constructor;auto;destruct H as [r [R _]];eapply E.raw_regular;exact R. Qed.
Print Assumptions forest_guarded.
