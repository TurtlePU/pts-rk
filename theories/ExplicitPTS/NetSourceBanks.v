From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetEnv NetProgram NetStore PRAMSourceTape.
Import ListNotations.

(** The port count and destination are physical unary chains. Each input
    port contributes one field. The cursor is rebuilt as its selector is
    emitted; the final cursor supplies the next stage's port count. *)
Inductive mark:=Before(dest:tree)|Past.
Inductive state:=Loop(left:tree)(where_:mark)(cursor:tree)(back:list code)
 |Selector(left:tree)(where_:mark)(todo out:tree)(projection:code)(back:list code)
 |Finish(count:tree)(back:list code)(tail:code)|Done(count:tree)(result:code).
Definition fresh:=fan(Op Right)(Op(Literal [])).
Definition preserved p:=Seq(Op Left)p.
Definition step s:=match s with
 |Loop (Bit false tl)(Before Nil)i back=>Loop tl Past (Bit false i)(fresh::back)
 |Loop (Bit false tl)(Before(Bit false d))i back=>Selector tl (Before d) i(Bit false Nil)(Op Left)back
 |Loop (Bit false tl)Past i back=>Selector tl Past i(Bit false Nil)(Op Left)back
 |Loop Nil Past i back=>Finish i back(Op Drop)
 |Selector tl flag(Bit false xs)out p back=>Selector tl flag xs(Bit false out)(Seq(Op Right)p)back
 |Selector tl flag Nil out p back=>Loop tl flag out(preserved p::back)
 |Finish n(p::ps)rest=>Finish n ps(fan p rest)|Finish n [] rest=>Done n rest|_=>s end.
Inductive steps:state->nat->state->Prop:=idle s:steps s 0 s|next s e n:steps(step s)n e->steps s(S n)e.
Lemma through a n b:steps a n b->forall m c,steps b m c->steps a(n+m)c.
Proof. induction 1;intros;cbn;auto using next. Qed.
Lemma selector t:forall j k tl flag back,steps(Selector tl flag(port_node t)(port_node j)(project k)back)(S t)
 (Loop tl flag(port_node(t+j))(preserved(project(t+k))::back)).
Proof. induction t;intros;[apply next,idle|apply next;replace(S t+j)with(t+S j)by lia;replace(S t+k)with(t+S k)by lia;apply(IHt(S j)(S k))]. Qed.
Lemma finishing ps:forall rest n,steps(Finish n(rev ps)rest)(S(length ps))(Done n(fold_right fan rest ps)).
Proof. induction ps using rev_ind;intros;[apply next,idle|rewrite rev_app_distr,fold_right_app,length_app;cbn [rev length fold_right List.app];replace(S(length ps+1))with(S(S(length ps)))by lia;apply next,IHps]. Qed.
Definition flag i dst:=if dst<?i then Past else Before(port_node(dst-i)).
Definition field_fee i dst:=if i=?dst then 1 else i+2.
Fixpoint cost k i d:=match k with 0=>0|S j=>field_fee i d+cost j(S i)d end.
Lemma emit_one k i d back:steps(Loop(port_node(S k))(flag i d)(port_node i)back)(field_fee i d)
 (Loop(port_node k)(flag(S i)d)(port_node(S i))(new_field i d::back)).
Proof. unfold flag,field_fee,new_field;destruct(Nat.lt_trichotomy i d)as [Lt|[Eq|Gt]].
 - rewrite (proj2(Nat.ltb_ge d i)ltac:(exact(Nat.lt_le_incl _ _ Lt))),(proj2(Nat.ltb_ge d (S i))ltac:(exact Lt)),(proj2(Nat.eqb_neq i d)ltac:(lia));
   replace(d-i)with(S(d-S i))by lia;replace(i+2)with(S(S i))by lia;apply next;pose proof(selector i 1 0(port_node k)(Before(port_node(d-S i)))back)as X;rewrite Nat.add_0_r in X;replace(i+1)with(S i)in X by lia;exact X.
 - subst d;rewrite Nat.ltb_irrefl,Nat.eqb_refl,Nat.sub_diag,(proj2(Nat.ltb_lt _ _)ltac:(apply Nat.lt_succ_diag_r));apply next,idle.
 - rewrite (proj2(Nat.ltb_lt _ _)Gt),(proj2(Nat.ltb_lt d(S i))ltac:(lia)),(proj2(Nat.eqb_neq i d)ltac:(lia));replace(i+2)with(S(S i))by lia;apply next;
   pose proof(selector i 1 0 (port_node k) Past back)as X;rewrite Nat.add_0_r in X;replace(i+1)with(S i)in X by lia;exact X. Qed.
Lemma emit k:forall i d back,steps(Loop(port_node k)(flag i d)(port_node i)back)(cost k i d)
 (Loop Nil(flag(i+k)d)(port_node(i+k))(rev(map(fun j=>new_field j d)(seq i k))++back)).
Proof. induction k;intros;[rewrite Nat.add_0_r;apply idle|]. cbn [cost seq map rev];rewrite <-app_assoc;cbn [List.app];replace(i+S k)with(S i+k)by lia;eapply through;[apply emit_one|apply IHk]. Qed.
Lemma cost_bound n:forall i d,cost n i d<=n*(i+n+2).
Proof. induction n;intros;[cbn;lia|cbn [cost];specialize(IHn(S i)d);unfold field_fee;destruct(_=?_);nia]. Qed.
Theorem store_program n d:d<n->exists v,steps(Loop(port_node n)(Before(port_node d))Nil [])v(Done(port_node n)(store_code n d)) /\v<=(n+3)^2.
Proof. intros D;pose proof(emit n 0 d [])as Go;unfold flag in Go;change(d<?0)with false in Go;
 cbn [Nat.add] in Go;rewrite Nat.sub_0_r,app_nil_r,(proj2(Nat.ltb_lt _ _) D)in Go;
 pose proof(finishing (map(fun j=>new_field j d)(seq 0 n))(Op Drop)(port_node n))as Finish;rewrite length_map,length_seq in Finish;
 exists(cost n 0 d+S(S n));split;[eapply through;[exact Go|apply next;exact Finish]|pose proof(cost_bound n 0 d)as B;cbn [Nat.add] in B;cbn [Nat.pow];nia]. Qed.
