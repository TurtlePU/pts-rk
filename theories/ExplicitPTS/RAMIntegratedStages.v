From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetVerifier NetSupervisor NetSourceApplication NetPhysicalCircuit NetBootFields NetDispatchCompiled PRAMWireControl PRAMCircuitRules PRAMCircuitLocal PRAMCodeEntry PRAMCodePattern PRAMStencil PRAMStencilScript PRAMGeneratorMachine RAMGeneratorNet RAMIntegratedVerifier.
Import ListNotations.
Definition outer s:=host(NetSupervisor.outer s).
Lemma native a mode c k m d v t:NetCircuit.runs m d v t->shaped m=true->
 path a mode c(outer(Machine k m))(S d)(S v)(outer(At k t)).
Proof.
 induction 1 as [out|m n d u w x Live Tick Trail IH];intro Sh.
 - apply one;apply routing with(t:=NetSupervisor.outer(At k out));destruct k;reflexivity.
 - assert(Alive:returning m=false)by(destruct m;try reflexivity;exfalso;eapply Live;reflexivity).
   pose proof(NetPhysicalCircuit.exact _ Sh)as Q;rewrite Tick in Q;pose proof(NetPhysicalCircuit.installed _ Sh)as T;rewrite Q in T;
   pose proof(PRAMCircuitLocal.round_exact m)as A;rewrite Tick in A;replace(S(w+u))with(w+S u)by lia;
   eapply advance;[eapply circuit_row;eassumption|apply IH,T].
Qed.
Lemma scripted_run a mode c k raw s d v t:RAMGeneratorNet.path(root a mode c k)s d v t->
 path a mode c(scripted k raw s)d v(scripted k raw t).
Proof. induction 1;[constructor|eapply advance;[apply generator_row;eassumption|assumption]]. Qed.
Lemma generated a mode c k raw f out d v B:
 RAMGeneratorNet.path(root a mode c k)(call(root a mode c k)(environment f []),[])d v(returned out,[])->d<=B->v<=B->
 bounded a mode c(scripted k raw(call(root a mode c k)(environment f []),[]))(outer(Generated k raw out))(S B)(S B).
Proof. intros P D V;exists(d+1),(v+1);split;[|lia];eapply link;[apply(scripted_run _ _ _ _ _ _ _ _ _ P)|apply one;
 apply generator_exit with(t:=NetSupervisor.outer(Generated k raw out));destruct k;reflexivity]. Qed.
Lemma fixed s:NetDispatchCompiled.step s=s->forall n t,NetDispatchCompiled.steps s n t->s=t.
Proof. intros E n;induction n;intros t T;inversion T;subst;auto;rewrite E in *;auto. Qed.
Lemma compile_prefix a mode c raw s n p:NetDispatchCompiled.steps s n(NetDispatchCompiled.finished p)->
 exists j,j<=n /\path a mode c(compiling raw s)j j(compiling raw(NetDispatchCompiled.finished p)).
Proof. revert s;induction n as [|n IH];intros s Run;inversion Run;subst;[exists 0;split;[lia|constructor]|].
 destruct s as [k val|out|];match goal with H:NetDispatchCompiled.steps _ n _|-_=>rename H into Tail end.
 - destruct(IH _ Tail)as [j [J Go]];exists(S j);split;[lia|eapply advance with(w:=1);[apply compile_row|exact Go]].
 - apply (fixed _ eq_refl)in Tail;inversion Tail;exists 0;split;[lia|constructor].
 - apply (fixed _ eq_refl)in Tail;discriminate.
Qed.
Lemma loaded a mode c raw s n pc:NetDispatchCompiled.steps s n(NetDispatchCompiled.finished(encode pc))->
 bounded a mode c(compiling raw s)(outer(Machine Verdict(Begin pc raw)))(S n)(S n).
Proof. intro P;destruct(compile_prefix a mode c raw _ _ _ P)as [j [J Go]];exists(j+1),(j+1);split;[|lia];eapply link;[exact Go|apply one];
 destruct(PRAMCodeEntry.entry pc)as [I [_ T]];now apply code_entry. Qed.
Lemma parsed a mode c raw ps e tape:bounded a mode c(outer(Generated Source raw(Cell ps(Cell e(Cell tape Nil)))))
 (compiling raw(NetDispatchCompiled.initial ps e tape))4 4.
Proof. exists 4,4;split;[|lia];do 4(eapply advance with(w:=1);[eapply routing;reflexivity|]);constructor. Qed.
