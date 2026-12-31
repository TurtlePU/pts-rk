From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetInput NetDispatchCompiled NetDispatcher NetDispatchSites
 PRAMPatternRules PRAMCodePattern PRAMState PRAMSourceTape PRAMScriptAssembly
 RAMSourceSize RAMSourceCompiler RAMSourceApplicationRules PRAMDispatchSubstitution PRAMDispatchTemplates PRAMDispatchLocal.
Import ListNotations.
Definition pool(k:NetDispatchCompiled.stage):=match k with NetDispatchCompiled.command=>another|NetDispatchCompiled.answer=>[exit_row]end.
Lemma good k:Forall PRAMPatternRules.linear(pool k).
Proof. destruct k;[exact linear_stock|constructor;[exact exit_linear|constructor]]. Qed.
Definition prepared s:=match s with running k p=>NetDispatchSites.valid(pool k)p /\closed p|_=>True end.
Lemma launched k x:wires x=[]->prepared(running k(search(pool k)x)).
Proof. intro X;split;[exists [];reflexivity|unfold closed,edges;cbn [roots flat_map List.app];rewrite X;reflexivity]. Qed.
Lemma complete_closed x:closed(found x)<->wires x=[].
Proof. unfold closed,edges;cbn [flat_map roots];now rewrite app_nil_r. Qed.
Lemma keep s:prepared s->prepared(NetDispatchCompiled.step s).
Proof.
 destruct s as [k p| | ];[|cbn;auto|cbn;auto];destruct p as [ps x|p ps cs seen ts vs|ps seen ts vs|x|x].
 1-3:destruct k;intros [V C];(split;[now apply preserved|eapply remains;[apply good|exact V|exact C]]).
 all:destruct k;cbn [NetDispatchCompiled.step];intros [V C];try exact I;apply launched,complete_closed,C.
Qed.

(** The three transfer rows pass one root through. A malformed compiler
    exit cannot occur on a run to a finished program. Every internal step
    uses the tested positive head or the fixed return trigger. *)
Inductive contraction:NetDispatchCompiled.state->NetDispatchCompiled.state->Prop:=
| dispatch k s h env t:
 In(NetDispatchSites.site s,h)(PRAMDispatchTemplates.table(pool k))->capture s=Some(h,env)->
 PRAMDispatchTemplates.rule(NetDispatchSites.site s)h=Some t->substitute env(PRAMDispatchTemplates.template(NetDispatchSites.site s)h)=s->
 (match s with found _|miss _=>False|_=>True end)->
 contraction(running k s)(running k(substitute env t))
| again x:contraction(running NetDispatchCompiled.command(found x))(running NetDispatchCompiled.command(search another x))
| exit_search x:contraction(running NetDispatchCompiled.command(miss x))(running NetDispatchCompiled.answer(search[exit_row]x))
| exit_program x:contraction(running NetDispatchCompiled.answer(found x))(finished x).
Inductive trace:NetDispatchCompiled.state->nat->NetDispatchCompiled.state->Prop:=
 |stay s:trace s 0 s|fire s t n u:contraction s t->trace t n u->trace s(S n)u.
Lemma active k s:(match s with found _|miss _=>False|_=>True end)->
 prepared(running k s)->contraction(running k s)(running k(NetDispatcher.step s)).
Proof. intros Active [V C];destruct(actual(pool k)s(good k)V(visible _ C))as [z[h[e[t[-> [I [H[R[P Q]]]]]]]]];
 rewrite <-Q;eapply dispatch with(h:=h)(env:=e);eassumption. Qed.
Lemma fixed s:NetDispatchCompiled.step s=s->forall k y,NetDispatchCompiled.steps s k y->y=s.
Proof. intros Eq k;induction k;intros y Tr;inversion Tr;subst;auto;rewrite Eq in *;auto. Qed.
Lemma closed_trace s n p:prepared s->NetDispatchCompiled.steps s n(finished p)->
 exists j,j<=n /\trace s j(finished p).
Proof.
 revert s;induction n as [|n IH];intros s V T;inversion T;subst;[exists 0;split;[lia|constructor]|].
 match goal with H:NetDispatchCompiled.steps _ n _|-_=>rename H into Tail end.
 destruct s as [k d|out|].
 - destruct(IH _ (keep _ V) Tail)as [j [J Go]];exists(S j);split;[lia|].
   destruct d as [ps x|p0 ps cs seen ts vs|ps seen ts vs|x|x].
   1-3:destruct k;(eapply fire;[eapply active;[exact I|exact V]|exact Go]).
   + destruct k;[eapply fire;[apply again|exact Go]|eapply fire;[apply exit_program|exact Go]].
   + destruct k;[eapply fire;[apply exit_search|exact Go]|];pose proof(fixed stopped eq_refl _ _ Tail);discriminate.
 - assert(F:forall k y,NetDispatchCompiled.steps(finished out)k y->y=finished out)
     by(intros k;induction k;intros y Tr;inversion Tr;subst;auto).
   apply F in Tail;inversion Tail;exists 0;split;[lia|constructor].
 - assert(F:forall k y,NetDispatchCompiled.steps stopped k y->y=stopped)
     by(intros k;induction k;intros y Tr;inversion Tr;subst;auto).
   apply F in Tail;discriminate.
Qed.
Lemma no_wires_start ports extra cs:wires(start_node(port_node ports)(port_node extra)(commands cs))=[].
Proof. unfold start_node;rewrite wire_packed;cbn [flat_map];rewrite (closed_wires _(port_copy ports)),(closed_wires _(port_copy extra)),
 (closed_wires _(all_shape cs));reflexivity. Qed.
Theorem application ports extra cs h w:Forall(fun c=>destination c<ports)cs->exists n,
 trace(initial(port_node ports)(port_node extra)(commands cs))n(finished(encode(NetInput.application ports h extra w cs 334))) /\
 n<=cost*(extra+ports+8+((ports+3)^2+20)*NetWords.agents(commands cs)).
Proof. intro D;destruct(NetDispatchCompiled.application ports extra cs h w D)as [n [T B]];destruct(closed_trace _ _ _ (launched NetDispatchCompiled.command _ (no_wires_start ports extra cs))T)as [v [V R]];exists v;split;[exact R|exact(Nat.le_trans _ _ _ V B)]. Qed.
