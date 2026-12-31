From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetNativeRules NetNativeLocal NetPhysicalCircuit NetCircuitSymbols NetCircuitPortTable NetCircuitBox PRAMGeneratorMachine PRAMWireControl PRAMGeneratorRules PRAMActivePair RAMGeneratorBridge RAMScalarRules RAMScalarEngine RAMGeneratorNet RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortFusion RAMPortScalar RAMPortScalarRun RAMPortScalarForeign RAMPortGenerator RAMPortGeneratorTable RAMPortScript RAMPortScriptRuntime.
Import ListNotations.
Set Universe Polymorphism.
Lemma pair_path {S A:Set} pos rules(g:graph S A)z h:PRAMActivePair.path pos rules g z h->
 forall y,0<z->equivalent h y->RAMPortTrace.path pos rules g z z y.
Proof. induction 1 as [g|g h o n P R IH];intros y K E;[lia|];destruct n as [|n].
 - inversion R;subst;apply RAMPortTrace.one;eapply reroute;[apply RAMPortGraph.same|apply PRAMActivePair.single,P|exact E].
 - change(RAMPortTrace.path pos rules g (1+Datatypes.S n)(1+Datatypes.S n)y);eapply RAMPortTrace.step;[apply PRAMActivePair.single,P|apply IH;[lia|exact E]]. Qed.
Section Dynamics.
Context {S A:Set}(j:RAMPortGenerator.symbol->S)(pos:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat))(roots:list script).
Hypotheses(polar:forall s,pos(j s)=RAMPortGenerator.positive s)(extension:forall p n,rules(j p)(j n)=option_map(place j)(RAMPortGenerator.table roots p n)).
Variables(f:nat->A)(o:term S A).
Lemma circuit_rules p n:rules(circuit_label j p)(circuit_label j n)=option_map(place(circuit_label j))(NetCircuitPortTable.table p n).
Proof. unfold circuit_label;rewrite extension,common_rule;destruct(NetCircuitPortTable.table p n);cbn;[f_equal;apply place_twice|reflexivity]. Qed.
Lemma scalar_rules p n:rules(scalar_label j p)(scalar_label j n)=option_map(place(scalar_label j))(RAMPortScalar.table p n).
Proof. unfold scalar_label;rewrite extension,RAMPortGenerator.scalar_rule;destruct(RAMPortScalar.table p n);cbn;[f_equal;apply place_twice|reflexivity]. Qed.
Lemma scal_polar p:pos(scalar_label j p)=RAMPortScalar.positive p.
Proof. unfold scalar_label;rewrite polar;apply scalar_polar. Qed.
Lemma circuit_done x k:RAMPortGraph.round pos rules(drawing j f o(circuit(Return x),k))1(drawing j f o(PRAMWireControl.returned x,k)).
Proof. rewrite result_graph;cbn [drawing];eapply reroute;[apply NetCircuitBox.exit_box| |apply RAMPortGraph.same];
 apply RAMPortTrace.firing;cbn [encounter];unfold circuit_label;rewrite !polar,extension;reflexivity. Qed.
Lemma scalar_done x k:RAMPortGraph.round pos rules(drawing j f o(@scalar physical_machine(finished x),k))1(drawing j f o(PRAMWireControl.returned x,k)).
Proof. rewrite scalar_result,result_graph;apply RAMPortTrace.firing;cbn [encounter];rewrite !polar,extension;reflexivity. Qed.
Lemma simulated root s w t:In root roots->RAMGeneratorNet.moves root s w t->valid_head(fst s)->valid_head(fst t) /\exists d v,
 RAMPortTrace.path pos rules(drawing j f o s)d v(drawing j f o t) /\d<=2 /\v<=w+1.
Proof. intros Member Move;destruct Move as [s r t F Sites Installed Size Run|k x|k m n w Live Sh Phys Tick|k x|k g q Fire|k r regs t u w Sh Tick];intro Good.
 - pose proof(ready_rule r t Run)as H;split;[apply ready_valid,H|];destruct(host_step roots root (fun k=>var(Some k)) s r t(var None)Member F Sites Installed Run)as [z [B P]];
   exists z,z;split;[|lia];rewrite(brought j f o s r F);eapply pair_path;[apply PRAMActivePair.connect;exact(PRAMActivePair.inject j _ pos _ rules polar extension _ _ _ P)|lia|apply arrived,H].
 - split;[exact I|exists 1,1;split;[apply RAMPortTrace.one,circuit_done|lia]].
 - split;[exact I|exists 1,w;split;[|lia]];apply RAMPortTrace.one;cbn [drawing];pose proof(NetCircuitBox.circuit_box (circuit_label j)pos rules(fun x=>polar(common x))circuit_rules f m(node(j circuit_exit)[cont j f o k])Sh Live)as R;rewrite Tick in R;exact R.
 - split;[exact I|exists 1,1;split;[apply RAMPortTrace.one,scalar_done|lia]].
 - split;[apply routed,next_shape with(g:=g),Fire|exists 1,1;split;[apply RAMPortTrace.one;apply(RAMPortScalarForeign.scalar_rule(scalar_label j)pos rules scal_polar scalar_rules f (node(j scalar_exit)[cont j f o k]) _ _ Fire)|lia]].
 - destruct Good as [L [Alive _]];split;[apply attached;[exact L|pose proof(NetNativeLocal.preserved _ Sh)as H;rewrite Tick in H;exact H]|];
   apply(RAMPortScalarForeign.arithmetic (scalar_label j)pos rules scal_polar scalar_rules f(node(j scalar_exit)[cont j f o k]) _ _ _ _ _ L Alive Sh Tick). Qed.
Theorem execution root s d v t:In root roots->RAMGeneratorNet.path root s d v t->valid_head(fst s)->exists n w,
 RAMPortTrace.path pos rules(drawing j f o s)n w(drawing j f o t) /\n<=2*d /\w<=v+d.
Proof. intros R P;induction P as [s|s t d v w y M P IH];intro G;[exists 0,0;split;[constructor|lia]|];
 destruct(simulated _ _ _ _ R M G)as [H [n [u [E [D V]]]]];destruct(IH H)as [m [a [T [N W]]]];exists(n+m),(u+a);split;[eapply RAMPortTrace.link;eassumption|lia]. Qed.
End Dynamics.
