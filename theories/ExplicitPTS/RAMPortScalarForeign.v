From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetNativeRules NetNativeLocal NetPortNative NetPortSymbols RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortBox RAMPortForeign RAMPortFusion RAMScalarRules RAMScalarEngine RAMPortScalar RAMPortScalarActions RAMPortScalarRun.
Import ListNotations.
Set Universe Polymorphism.
Section Lift.
Context {S A:Set}(j:RAMPortScalar.symbol->S)(pos:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat)).
Hypotheses (polar:forall s,pos(j s)=RAMPortScalar.positive s)(extension:forall p n,rules(j p)(j n)=option_map(place j)(RAMPortScalar.table p n)).
Variable f:nat->A.
Variable o:term S A.
Definition connect:=ports(fun k=>var(f k))o.
Definition graph_of c:=graft j connect(image(fun k=>var(Some k))c(var None)).
Definition continuation_of r regs:=sub_term connect(rename j(continuation(fun k=>var(Some k))r regs(var None))).
Lemma arithmetic_core p n:rules(j(Core p))(j(Core n))=option_map(place(fun x=>j(Core x)))(NetPortNative.table p n).
Proof. rewrite extension,installed;destruct(NetPortNative.table p n);cbn;[f_equal;apply place_twice|reflexivity]. Qed.
Lemma scalar_rule g q:RAMScalarRules.fire g=Some q->round pos rules(graph_of(machine_cell g))1(graph_of(route q)).
Proof. intro F;unfold graph_of;rewrite executed;destruct g as [c x xs|p xs];[|discriminate];
 eapply pair_graph_step;[exact polar|exact extension|apply principal_step,F]. Qed.
Lemma scoped_data x:sub_term connect(rename j(datum(fun k=>var(Some k))x))=rename(fun z=>j(Core z))(NetPortNative.cell(fun k=>var(f k))x).
Proof. unfold datum,RAMPortScalar.data,connect;induction x;cbn [ports NetPortNative.cell RAMPortScalar.data PRAMPortData.datum rename sub_term map];congruence. Qed.
Lemma native_image r regs t:graph_of(backend r regs t)=open_region(fun z=>j(Core z))(fun k=>var(f k))t(continuation_of r regs).
Proof. unfold graph_of;cbn [image];rewrite join_foreign;reflexivity. Qed.
Lemma callback r xs regs:length xs<=2->length regs=reply_ports r->
 round pos rules(equation(node(j(Core(Reply(count_of(length xs)))))(map(fun x=>rename(fun z=>j(Core z))(NetPortNative.cell(fun k=>var(f k))x))xs))(continuation_of r regs))1(graph_of(attach r regs(Done xs))).
Proof. intros N L;pose proof(pair_graph_step j connect _ pos _ rules polar extension _ _ _ (callback_pair(fun k=>var(Some k))r xs regs(var None)N L))as P;
 unfold graft in P;cbn [place sub_graph rename sub_term] in P;rewrite !map_map in P;
 assert(B:map (fun x=>sub_term connect (rename j (datum(fun k=>var(Some k))x)))xs=map(fun x=>rename(fun z=>j(Core z))(NetPortNative.cell(fun k=>var(f k))x))xs)by(apply map_ext;apply scoped_data);
 rewrite B in P;exact P. Qed.
Lemma arithmetic r regs t u w:length regs=reply_ports r->NetNativeLocal.active t->typed t=true->parallel t=(u,w)->
 exists d v,RAMPortTrace.path pos rules(graph_of(backend r regs t))d v(graph_of(attach r regs u)) /\d<=2 /\v<=w+1.
Proof. intros L Live H E;set(i:=fun h=>j(Core h));set(k:=continuation_of r regs);pose proof(native_box i pos rules (fun h=>polar(Core h))arithmetic_core f t k H Live)as R;rewrite E in R;
 assert(B:round pos rules(graph_of(backend r regs t))w(box i f u k))by(rewrite native_image;eapply reroute;[apply back,reattach|exact R|constructor]);
 destruct(NetNativeLocal.returns u)as [[xs ->]|Run].
 - pose proof(preserved t H)as U;rewrite E in U;change(length xs<=?2=true)in U;apply Nat.leb_le in U;
   assert(P:round pos rules(box i f(Done xs)k)1(graph_of(attach r regs(Done xs)))).
   { eapply reroute;[apply forward_reply|apply callback;assumption|apply RAMPortGraph.same]. }
   exists 2,(w+1);split;[eapply RAMPortTrace.step;[exact B|apply RAMPortTrace.one,P]|lia].
 - assert(U:attach r regs u=backend r regs u)by(destruct u;try reflexivity;exfalso;eapply Run;reflexivity);
   rewrite U,(native_image r regs u);exists 1,w;split;[apply RAMPortTrace.one;eapply reroute;[apply RAMPortGraph.same|exact B|apply reattach]|lia].
Qed.
End Lift.
