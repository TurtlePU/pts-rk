From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetGates NetCircuit NetVerifier NetPhysicalCircuit NetNativeRules NetBootFields NetSourceApplication PRAMGeneratorMachine PRAMWireControl PRAMCircuitLocal NetSupervisor.
Import ListNotations.
Inductive firing a mode c:NetSupervisor.state->NetSupervisor.state->nat->Prop:=
 |host s t:arrival a mode c s=Some t->firing a mode c s t 1
 |words p q:NetWords.fire p=Some q->firing a mode c(outer(FromWords p))(outer(FromWords q))1
 |bits p q:NetBits.fire c p=Some q->firing a mode c(outer(FromBits p))(outer(FromBits q))1
 |circuit k m n w:returning m=false->shaped m=true->resolved m n w->pulse m=(n,w)->firing a mode c(outer(Machine k m))(outer(Machine k n))w
 |generator k raw m n w:live m->PRAMWireControl.fire(focus m [])=(focus n [],w)->firing a mode c(outer(Generate k raw m))(outer(Generate k raw n))w
 |compiler raw s:(forall p,s<>Ready p)->firing a mode c(outer(Compile raw s))(outer(Compile raw(NetSourceApplication.step s)))1.
Inductive path a m c:NetSupervisor.state->nat->nat->NetSupervisor.state->Prop:=zero s:path a m c s 0 0 s
 |next s t n v w u:firing a m c s t w->path a m c t n v u->path a m c s(S n)(w+v)u.
Definition budget a m c s t d v:=exists i j,path a m c s i j t /\i<=d /\j<=v.
Lemma link a m c x r w y:path a m c x r w y->forall i j z,path a m c y i j z->path a m c x(r+i)(w+j)z.
Proof. induction 1;intros;cbn;auto;rewrite <-Nat.add_assoc;eapply next;eauto. Qed.
Lemma single a m c s t w:firing a m c s t w->budget a m c s t 4(4*w).
Proof. intro F;exists 1,(w+0);split;[eapply next;[exact F|constructor]|lia]. Qed.
Lemma idle a m c s:budget a m c s s 4 0. Proof. exists 0,0;split;[constructor|lia]. Qed.
Definition shaped_state s:=match s with Machine _ n=>shaped n|_=>true end.
Lemma parser a m c raw p h tape:budget a m c(outer(Generated Source raw(Cell p(Cell h(Cell tape Nil)))))(outer(Compile raw(Start p h tape)))4 4.
Proof. exists 4,4;split;[repeat(eapply next with(w:=1);[apply host;reflexivity|]);constructor|lia]. Qed.
Ltac passive_case Eq:=inversion Eq;subst;split;[reflexivity|apply idle].
Ltac host_case Eq:=inversion Eq;subst;split;[reflexivity|apply single with(w:=1);apply host;reflexivity].
Lemma routing a m c s t v:NetVerifier.step a m c s=(t,v)->shaped_state s=true->shaped_state t=true /\budget a m c(outer s)(outer t)4(4*v).
Proof. intros Eq Shape;destruct s as [p|p|x|k u|k x|k raw p|k raw xs|raw pc|x].
 - destruct p as [op x args|x];[|host_case Eq]. cbn [NetVerifier.step] in Eq;destruct(NetWords.fire(Meet op x args))as [q|]eqn:T;[inversion Eq;subst;split;[reflexivity|apply single,words,T]|passive_case Eq].
 - destruct p as [k x args| |[k x args|x]];try(host_case Eq);cbn [NetVerifier.step] in Eq;
   match type of Eq with context[NetBits.fire c ?p]=>destruct(NetBits.fire c p)as [q|]eqn:T;[inversion Eq;subst;split;[reflexivity|apply single,bits,T]|passive_case Eq]end.
 - host_case Eq.
 - destruct(answer_or_ready u)as [[x ->]|Live];[destruct k;host_case Eq|].
   assert(S:NetVerifier.step a m c(Machine k u)=let '(n,w):=round u in(Machine k n,w))by(destruct u;try discriminate;reflexivity);
   rewrite S in Eq;destruct(round u)as [n w]eqn:T;inversion Eq;subst;pose proof(NetPhysicalCircuit.exact u Shape)as X;pose proof(installed u Shape)as Y;pose proof(round_exact u)as R;rewrite T in X,R;rewrite X in Y;split;[exact Y|apply single,circuit;assumption].
 - destruct k;try(host_case Eq);destruct x;try(host_case Eq);passive_case Eq.
 - destruct(done_or_live _ p)as [[x ->]|Live];[destruct k;host_case Eq|].
   assert(S:NetVerifier.step a m c(Generate k raw p)=let '(n,w):=tick p in(Generate k raw n,w))by(destruct p;try contradiction;reflexivity);
   rewrite S in Eq;destruct(tick p)as [n w]eqn:T;inversion Eq;subst;split;[reflexivity|apply single,generator;[exact Live|rewrite(simulation p Live []),T;reflexivity]].
 - destruct k;[host_case Eq|]. destruct xs as [| | | | |p xs| | | | ];try(passive_case Eq);destruct xs as [| | | | |h xs| | | | ];try(passive_case Eq);destruct xs as [| | | | |tape xs| | | | ];try(passive_case Eq);destruct xs;try(passive_case Eq);inversion Eq;subst;split;[reflexivity|apply parser].
 - destruct pc;try(host_case Eq). all:inversion Eq;subst;split;[reflexivity|apply single,compiler;discriminate].
 - passive_case Eq. Qed.
Theorem realize a m c s d v t:NetVerifier.path a m c s d v t->shaped_state s=true->budget a m c(outer s)(outer t)(4*d)(4*v).
Proof. induction 1 as [s|s u d v w t Eq Trail IH];intro Sh;[exists 0,0;split;[constructor|lia]|]. destruct(routing a m c s u w Eq Sh)as [G [i [j [A [I J]]]]];destruct(IH G)as [p [q [B [P Q]]]];exists(i+p),(j+q);split;[eapply link;eassumption|lia]. Qed.
