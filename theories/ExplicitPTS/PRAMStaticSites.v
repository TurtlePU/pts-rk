From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit PRAMGeneratorMachine.
Import ListNotations.
Fixpoint sites q:=q::match q with
 |select i=>map select (seq 0 i)|compose a b|both a b|choice a b=>sites a++sites b
 |iterate p=>sites p|_=>[] end.
Lemma site_root q:In q (sites q).
Proof. destruct q;cbn;auto. Qed.
Definition immediate p q:=match p with
 |select i=>exists j,j<i /\ q=select j
 |compose a b|both a b|choice a b=>q=a \/q=b|iterate a=>q=a|_=>False end.
Lemma site_child p q:immediate p q->incl (sites q) (sites p).
Proof.
 destruct p;cbn [immediate];try contradiction.
 - intros [j [L ->]] a;cbn [sites];intros [Eq|P];right;[subst;apply in_map,in_seq;lia|].
   apply in_map_iff in P as [r [<- In]];apply in_map,in_seq;apply in_seq in In;lia.
 - intros [-> | ->] t T;right;apply in_or_app;auto.
 - intros [-> | ->] t T;right;apply in_or_app;auto.
 - intros [-> | ->] t T;right;apply in_or_app;auto.
 - intros -> t T;right;exact T.
Qed.
Lemma site_closed p:forall q,In q (sites p)->forall r,immediate q r->In r (sites p).
Proof.
 induction p;intros q Q r R;cbn [sites] in Q;destruct Q as [<-|Q].
 all: try solve [apply (site_child _ _ R),site_root].
 all: try contradiction.
 all: try solve [apply in_app_or in Q;right;apply in_or_app;destruct Q;[left;eapply IHp1|right;eapply IHp2];eassumption].
 all: try solve [right;eapply IHp;eassumption].
 apply in_map_iff in Q as [j [<- G]];destruct R as [l [J ->]];right;apply in_map,in_seq;apply in_seq in G;lia.
Qed.
Definition literal_size q:=match q with literal t=>agents t|_=>0 end.
Definition largest_literal p:=fold_right Nat.max 0 (map literal_size(sites p)).
Lemma bounded_literal p t:In (literal t) (sites p)->agents t<=largest_literal p.
Proof. unfold largest_literal;induction(sites p) as [|s ss IH];cbn;[tauto|intros [->|I];[apply Nat.le_max_l|specialize(IH I);lia]]. Qed.
Section Control.
Context {e:engine} (root:script).
Definition known p:=In p (sites root).
Fixpoint in_control (m:machine e):Prop:=match m with
 |enter p _=>known p|seek i _=>known(select i)
 |then_do q n|pair_rhs q _ n|counted q _ n=>known q /\ in_control n
 |pair_lhs _ n|replace_by _ n|recover _ _ n=>in_control n
 |inspect p q _ _=>known p /\ known q|PRAMGeneratorMachine.repeat p _ _=>known p|_=>True end.
Lemma known_child p q:known p->immediate p q->known q.
Proof. intros P Q;exact (site_closed root p P q Q). Qed.
Lemma enters p t:known p->in_control(fst(tick(@enter e p t))).
Proof.
 destruct p;intros K;destruct t;cbn [in_control tick fst];
 try solve [exact I|exact K].
 all: try split;apply (known_child _ _ K);cbn;tauto.
Qed.
Lemma selection i t:known(select i)->in_control(fst(tick(@seek e i t))).
Proof. intros K;destruct t;destruct i;cbn [tick in_control fst erase];try tauto.
 split;[eapply known_child;[exact K|cbn;exists i;split;[lia|reflexivity]]|exact I].
Qed.
Lemma lift (wrap:machine e->machine e) m:live m->in_control(fst(tick m))->
 (forall x,in_control x->in_control(wrap x))->
 (forall x y w,live x->tick x=(y,w)->tick(wrap x)=(wrap y,w))->
 in_control(fst(tick(wrap m))).
Proof. intros L I W T;destruct(tick m)as [z k]eqn:G;rewrite (T m z k L G);apply W,I. Qed.
Ltac active_wrap wrap inner IH:=destruct(done_or_live e inner) as [[result ->]|L];
 [destruct result;cbn [in_control tick fst];tauto
 |apply(lift wrap inner L);[apply IH;tauto|intros;cbn [in_control];tauto|frame_tick wrap]].
Lemma preserved m:in_control m->in_control (fst(tick m)).
Proof.
 induction m;intro K.
 - exact I.
 - apply enters,K.
 - destruct m;cbn [tick];repeat match goal with |-context [let '(_,_) := ?t in _]=>destruct t end;exact I.
 - cbn [tick];destruct(answer e s);[exact I|destruct(advance e s);exact I].
 - cbn [in_control] in K;active_wrap (@then_do e q) m IHm.
 - cbn [in_control] in K;active_wrap (@pair_rhs e right y) m IHm.
 - cbn [in_control] in K;active_wrap (@pair_lhs e left) m IHm.
 - cbn [in_control] in K;active_wrap (@replace_by e t) m IHm.
 - apply selection,K.
 - destruct left;exact I.
 - cbn [in_control] in K;active_wrap (@recover e back right) m IHm.
 - destruct back;exact I.
 - cbn [in_control] in K;destruct test;cbn [tick in_control fst erase];tauto.
 - destruct clock;cbn [tick in_control fst];try exact I;try exact K;destruct b;cbn [in_control fst];tauto.
 - cbn [in_control] in K;active_wrap (@counted e body clock) m IHm.
Qed.
Theorem reachable_sites s d w out:path s d w out->in_control s->in_control out.
Proof. induction 1;intro K;[exact K|apply IHpath;pose proof(preserved _ K)as P;rewrite H0 in P;exact P]. Qed.
End Control.
Corollary fixed_program (e:engine) p t d w out:path (@enter e p t) d w out->in_control p out.
Proof. intro P;apply (@reachable_sites e p _ _ _ _ P),site_root. Qed.
