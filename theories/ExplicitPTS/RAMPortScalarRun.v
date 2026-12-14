From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetNativeRules NetNativeLocal NetPortSymbols NetPortNative PRAMGeneratorMachine RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortBox RAMPortForeign RAMScalarRules RAMScalarEngine RAMScalarCorrect RAMPortScalar RAMPortScalarActions.
Import ListNotations.
Set Universe Polymorphism.
Definition valid c:=match c with backend r xs t=>length xs=reply_ports r /\NetNativeLocal.active t /\typed t=true|_=>True end.
Lemma attached r xs t:length xs=reply_ports r->typed t=true->valid(attach r xs t).
Proof. destruct t;cbn [attach valid];auto;intros L T;repeat split;try assumption;discriminate. Qed.
Lemma routed g:proper g->valid(route g).
Proof. destruct g as [c x xs|p xs];[exact(fun _=>I)|];destruct p;destruct xs as [|x [|y [|z zs]]];try exact(fun _=>I).
 all:cbn [proper output_ports length];intros P;apply attached;[cbn [length] in *;lia|destruct p;reflexivity]. Qed.
Lemma next_shape g q:RAMScalarRules.fire g=Some q->proper q.
Proof. destruct g as [c x xs|p xs];[|discriminate];unfold RAMScalarRules.fire;destruct(NetWords.inspect x)as [[h ch]|];try discriminate;destruct(length xs=?controls c);try discriminate;
 destruct(RAMScalarRules.rule c h)as [r|]eqn:R;try discriminate;intro E;inversion E;subst;pose proof(proj2(proj2(linear_rules _ _ _ R)))as T;
 destruct r;cbn [plug_net proper] in *;now rewrite length_map. Qed.
Definition installed p n:table(Core p)(Core n)=option_map(RAMPortInjection.place Core)(NetPortNative.table p n).
Proof. destruct p;try destruct h;try destruct n0;reflexivity. Qed.
Section Executor.
Context {A:Set}(f:nat->A)(o:term RAMPortScalar.symbol A).
Local Abbreviation img c := (image(fun j=>var(f j))c o).
Local Abbreviation traj x r w y := (RAMPortTrace.path positive table x r w y).
Lemma raw_rule g q:RAMScalarRules.fire g=Some q->round positive table(img(machine_cell g))1(img(route q)).
Proof. intro F;rewrite executed;destruct g as [c x xs|p xs];[apply RAMPortTrace.firing,principal_step,F|discriminate]. Qed.
Lemma native_step r regs t u w:length regs=reply_ports r->NetNativeLocal.active t->typed t=true->NetNativeLocal.parallel t=(u,w)->
 exists d v,traj(img(backend r regs t))d v(img(attach r regs u)) /\d<=2 /\v<=w+1.
Proof. intros L Live H E;set(k:=continuation(fun j=>var(f j))r regs o);pose proof(native_box Core positive table (fun _=>eq_refl)installed f t k H Live)as R;rewrite E in R;
 assert(B:round positive table(img(backend r regs t))w(box Core f u k))by(eapply RAMPortTrace.reroute;[apply back,reattach|exact R|constructor]);
 destruct(NetNativeLocal.returns u)as [[xs ->]|Run].
 - pose proof(preserved t H)as U;rewrite E in U;change(length xs<=?2=true)in U;apply Nat.leb_le in U;
   assert(P:round positive table(box Core f(Done xs)k)1(img(attach r regs(Done xs)))).
   { eapply RAMPortTrace.reroute;[apply forward_reply| |apply RAMPortGraph.same];rewrite data_bank;apply RAMPortTrace.firing,callback_pair;assumption. }
   exists 2,(w+1);split;[eapply RAMPortTrace.step;[exact B|apply RAMPortTrace.one,P]|lia].
 - assert(U:attach r regs u=backend r regs u)by(destruct u;try reflexivity;exfalso;eapply Run;reflexivity);
   rewrite U;exists 1,w;split;[apply RAMPortTrace.one;eapply RAMPortTrace.reroute;[apply RAMPortGraph.same|exact B|apply reattach]|lia].
Qed.
Lemma step_cost c p w:valid c->observe c=None->RAMScalarEngine.advance c=(p,w)->valid p /\exists d v,traj(img c)d v(img p) /\d<=2 /\v<=w+1.
Proof. destruct c as [g|r regs t|x|];intros Good Live Step.
 - cbn [RAMScalarEngine.advance] in Step;destruct(RAMScalarRules.fire g)as [q|]eqn:R;inversion Step;subst;[split;[apply routed,next_shape with(g:=g),R|exists 1,1;split;[apply RAMPortTrace.one,raw_rule,R|lia]]|split;[exact I|exists 0,0;split;[constructor|lia]]].
 - destruct Good as [L [X H]];cbn [RAMScalarEngine.advance] in Step;destruct(NetControl.tick t)as [u v]eqn:E;inversion Step;subst;pose proof(functional _ H)as T;rewrite E in T;split;
   [apply attached;[exact L|pose proof(preserved _ H)as Y;rewrite T in Y;exact Y]|apply(native_step _ _ _ _ _ L X H T)].
 - discriminate.
 - inversion Step;subst;split;[exact I|exists 0,0;split;[constructor|lia]].
Qed.
Theorem external c d w x:external_path physical_machine c d w x->valid c->exists n v,
 traj(img c)n v(result(fun j=>var(f j))x o) /\n<=2*d /\v<=w+d.
Proof. induction 1 as [s t E|s p d v w x Live Tick Trail IH];intro V.
 - destruct s;try discriminate;inversion E;subst;exists 0,0;split;[constructor|lia].
 - destruct(step_cost _ _ _ V Live Tick)as [U [n [u [M [N K]]]]];destruct(IH U)as [m [j [P [J W]]]];exists(n+m),(u+j);split;[eapply RAMPortTrace.link;eassumption|lia]. Qed.
End Executor.
