From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetVerifier NetSupervisor NetPhysicalCircuit
 NetNativeLocal NetDispatchCompiled PRAMWireControl PRAMCircuitLocal PRAMCodeReadback PRAMCodePattern
 RAMScalarRules RAMScalarEngine RAMGeneratorBridge RAMGeneratorNet RAMIntegratedVerifier.
Import ListNotations.

Definition local_view (s:PRAMWireControl.state physical_machine) :=
 let next h k w:=Some((h,k),w) in
 match fetch s with
 |Some r=>option_map(fun t=>(t,1))(run_rule physical_machine r)
 |None=>let '(h,k):=s in match h with
   |circuit(Return t)=>next(returned t)k 1
   |circuit m=>let '(q,w):=pulse m in next(circuit q)k w
   |scalar(finished t)=>next(returned t)k 1
   |scalar(machine_cell g)=>option_map(fun q=>((@scalar physical_machine(RAMScalarEngine.route q),k),1))(RAMScalarRules.fire g)
   |scalar(backend r regs t)=>let '(q,w):=NetNativeLocal.parallel t in next(@scalar physical_machine(attach r regs q))k w
   |_=>None end end.
Lemma local_sound p s w t:RAMGeneratorNet.moves p s w t->local_view s=Some(t,w).
Proof.
 intros M;destruct M as [s r t F I J D T|k u|k m n w Alive Good R E|k u|k g q Go|k r regs t t' w Good T].
 - unfold local_view;now rewrite F,T.
 - reflexivity.
 - assert(F:forall k,local_view(@circuit physical_machine m,k)=let '(q,u):=pulse m in Some((circuit q,k),u)).
   { intros;destruct m;try discriminate;reflexivity. } now rewrite F,E.
 - reflexivity.
 - cbn [local_view fetch];now rewrite Go.
 - cbn [local_view fetch];now rewrite T.
Qed.

Definition view a mode c (s:RAMIntegratedVerifier.state) :option(RAMIntegratedVerifier.state*nat):=
 let emit t:=Some(t,1) in match s with
 |host n=>match NetSupervisor.arrival a mode c n with Some t=>emit(RAMIntegratedVerifier.route t)|None=>
   match n with
   |outer(FromWords p)=>option_map(fun q=>(host(outer(FromWords q)),1))(NetWords.fire p)
   |outer(FromBits p)=>option_map(fun q=>(host(outer(FromBits q)),1))(NetBits.fire c p)
   |outer(Machine k m)=>let '(q,w):=pulse m in Some(host(outer(Machine k q)),w)
   |_=>None end end
 |scripted k raw (returned x,[])=>option_map(fun t=>(RAMIntegratedVerifier.route t,1))
       (NetSupervisor.arrival a mode c(outer(Generate k raw(PRAMGeneratorMachine.done x))))
 |scripted k raw p=>option_map(fun tw=>(scripted k raw(fst tw),snd tw))(local_view p)
 |compiling raw(NetDispatchCompiled.running k p)=>emit(compiling raw(NetDispatchCompiled.step(NetDispatchCompiled.running k p)))
 |compiling raw(NetDispatchCompiled.finished p)=>emit(host(outer(Machine Verdict(Begin(read_code p)raw))))
 |_=>None end.
Lemma host_word a m c p q:NetWords.fire p=Some q->NetSupervisor.arrival a m c(outer(FromWords p))=None.
Proof. destruct p;try discriminate;reflexivity. Qed.
Lemma host_bit a m c p q:NetBits.fire c p=Some q->NetSupervisor.arrival a m c(outer(FromBits p))=None.
Proof. destruct p as [| |[|]];try discriminate;reflexivity. Qed.
Lemma host_circuit a m c k p:returning p=false->NetSupervisor.arrival a m c(outer(Machine k p))=None.
Proof. destruct p;try discriminate;reflexivity. Qed.
Lemma scripts a m c k raw s w t:RAMGeneratorNet.moves(RAMIntegratedVerifier.root a m c k)s w t->
 view a m c(scripted k raw s)=Some(scripted k raw t,w).
Proof.
 intro M;pose proof(local_sound _ _ _ _ M)as E;destruct s as [h stack];destruct h.
 1:destruct stack;[discriminate|].
 all:cbn [view];now rewrite E.
Qed.
Theorem move_view a m c s w t:RAMIntegratedVerifier.moves a m c s w t->view a m c s=Some(t,w).
Proof.
 intro Move;destruct Move as [s t R|s t R|s t R|k p q w L Sh Sub T|k raw p q w M|k raw x t R|raw k s|raw p I G].
 - unfold view;now rewrite R.
 - unfold view;now rewrite(host_word a m c s t R),R.
 - unfold view;now rewrite(host_bit a m c s t R),R.
 - unfold view;now rewrite(host_circuit a m c k p L),T.
 - apply scripts,M.
 - unfold view;now rewrite R.
 - reflexivity.
 - unfold view;now rewrite readback.
Qed.
Theorem one_successor a m c s w t v u:
 RAMIntegratedVerifier.moves a m c s w t -> RAMIntegratedVerifier.moves a m c s v u -> t=u /\ w=v.
Proof. intros M N;pose proof(move_view _ _ _ _ _ _ M)as E;pose proof(move_view _ _ _ _ _ _ N)as F;
 rewrite E in F;inversion F;auto. Qed.
Lemma halted a m c x w t:~ RAMIntegratedVerifier.moves a m c(host(outer(Halt x)))w t.
Proof. intro M;pose proof(move_view _ _ _ _ _ _ M)as E;discriminate. Qed.
Theorem unique_answer a m c s r v x:RAMIntegratedVerifier.path a m c s r v(host(outer(Halt x)))->
 forall d w y,RAMIntegratedVerifier.path a m c s d w(host(outer(Halt y)))->x=y /\r=d /\v=w.
Proof.
 intros Run;remember(host(outer(Halt x)))as endstate eqn:E;induction Run as [s|s t r v k out Move Run IH];intros d w y Other;inversion Other;subst.
 - repeat split;congruence.
 - exfalso;eapply halted;eassumption.
 - exfalso;eapply halted;eassumption.
 - match goal with H:RAMIntegratedVerifier.moves _ _ _ _ _ _ |- _ =>
   first [constr_eq H Move;fail 1|destruct(one_successor _ _ _ _ _ _ _ _ Move H)as [-> ->]] end.
   match goal with P:RAMIntegratedVerifier.path _ _ _ _ _ _ (host(outer(Halt y)))|-_=>
    destruct(IH eq_refl _ _ _ P)as [-> [-> ->]];auto end.
Qed.
