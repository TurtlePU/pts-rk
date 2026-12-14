From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetPortSymbols NetCircuitSymbols NetCircuitPortTable NetCircuitGraph NetCircuitWires NetCircuitBox PRAMCircuitRules PRAMPortData PRAMGeneratorMachine PRAMWireControl PRAMGeneratorRules RAMGeneratorBridge RAMScalarRules RAMScalarEngine RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft RAMPortBox RAMPortForeign RAMPortFusion RAMPortScalar RAMPortScalarRun RAMPortScalarForeign RAMPortGenerator RAMPortScript.
Import ListNotations.
Set Universe Polymorphism.
Lemma enter_box {S A:Set}(i:NetCircuitSymbols.symbol->S)(f:nat->A)p x(out:term S A):
 equivalent(NetCircuitBox.box i f(Begin p x)out)(equation(rename i(NetCircuitGraph.code f p))(node(i NetCircuitSymbols.Apply)[rename i(NetCircuitGraph.data f x);out])).
Proof. unfold NetCircuitBox.box;eapply across;[apply forward;unfold NetCircuitBox.body;rewrite RAMPortInjection.boundary;apply NetCircuitTopology.current_output|];
 unfold NetCircuitBox.body;cbn [NetCircuitGraph.machine NetCircuitPortTable.launch place rename sub_graph sub_term map];rewrite <-data_raise,<-code_raise,!raise_port,!lowered;constructor. Qed.
Definition ready(h:head physical_machine):Prop:=match h with circuit(Begin _ _)|scalar(machine_cell(meet _ _ _))=>True|circuit _|scalar _=>False|_=>True end.
Definition valid_head(h:head physical_machine):Prop:=match h with scalar u=>valid u|_=>True end.
Lemma ready_output op args h:output_head physical_machine op args=Some h->ready h.
Proof. destruct op;try destruct op;destruct args as [|x [|y [|b [|z zs]]]];intro E;inversion E;exact I. Qed.
Lemma ready_rule r t:run_rule physical_machine r=Some t->ready(fst t).
Proof. unfold run_rule;destruct(NetWords.inspect(principal r))as [[h ch]|];try discriminate;destruct(PRAMGeneratorRules.rule(RAMGeneratorBridge.symbol r)h)as [[[p args]ks]|];try discriminate;
 destruct(output_head physical_machine p _)as [v|]eqn:E;intro Run;inversion Run;apply(ready_output _ _ _ E). Qed.
Lemma ready_valid h:ready h->valid_head h.
Proof. destruct h;try exact(fun _=>I);destruct s;try exact(fun _=>I);cbn [ready];tauto. Qed.
Section Runtime.
Context {S A:Set}(j:RAMPortGenerator.symbol->S)(f:nat->A)(o:term S A).
Definition inputs_at:=ports(fun k=>var(f k))o.
Definition circuit_label n:=j(common n).
Definition scalar_label n:=j(scalar_symbol n).
Definition read_data x:=rename circuit_label(NetCircuitGraph.data f x).
Local Definition source_wire (k:nat):=(@var RAMPortGenerator.symbol(option nat)(Some k)).
Local Abbreviation result_wire:=(@var RAMPortGenerator.symbol(option nat)None).
Definition cont k:=sub_term inputs_at(rename j(frame_tail source_wire k result_wire)).
Definition shell s:=graft j inputs_at(surface source_wire s result_wire).
Definition drawing(s:PRAMWireControl.state physical_machine):graph S A:=let '(h,k):=s in match h with
 |circuit m=>NetCircuitBox.box circuit_label f m(node(j circuit_exit)[cont k])
 |scalar chip=>RAMPortScalarForeign.graph_of scalar_label f(node(j scalar_exit)[cont k])chip
 |_=>shell s end.
Lemma read_datum x:sub_term inputs_at(rename j(RAMPortGenerator.datum source_wire x))=read_data x.
Proof. unfold RAMPortGenerator.datum,read_data,NetCircuitGraph.data;induction x;cbn [PRAMPortData.datum NetCircuitSymbols.datum rename sub_term map];rewrite ?IHx,?IHx1,?IHx2,?IHx3;reflexivity. Qed.
Lemma read_code p:sub_term inputs_at(rename j(RAMPortGenerator.code source_wire p))=rename circuit_label(NetCircuitGraph.code f p).
Proof. induction p;cbn [RAMPortGenerator.code NetCircuitGraph.code NetCircuitSymbols.program rename sub_term map];try destruct g;cbn [map sub_term rename];rewrite ?IHp1,?IHp2,?read_datum;reflexivity. Qed.
Lemma scalar_datum k x:
 sub_term (RAMPortScalarForeign.connect f(node(j scalar_exit)[cont k]))(rename scalar_label(RAMPortScalar.datum(fun i=>var(Some i))x))=read_data x.
Proof. unfold RAMPortScalar.datum,read_data,NetCircuitGraph.data;induction x;cbn [PRAMPortData.datum NetCircuitSymbols.datum rename sub_term map];rewrite ?IHx,?IHx1,?IHx2,?IHx3;reflexivity. Qed.
Lemma brought s r:fetch s=Some r->drawing s=shell s.
Proof. destruct s as [h k];destruct h;try reflexivity;discriminate. Qed.
Lemma circuit_shell p x k:equivalent(shell(circuit(Begin p x),k))(drawing(circuit(Begin p x),k)).
Proof. apply back;cbn [drawing];unfold shell,graft;cbn [surface host fst snd place rename sub_term sub_graph map];rewrite read_code,read_datum;apply enter_box. Qed.
Lemma scalar_shell c x xs k:shell(@scalar physical_machine(machine_cell(meet c x xs)),k)=drawing(@scalar physical_machine(machine_cell(meet c x xs)),k).
Proof. unfold drawing,shell,RAMPortScalarForeign.graph_of,graft;cbn [surface host fst snd image action RAMPortScalar.call place sub_graph rename sub_term map];
 rewrite !map_app,!map_map;cbn [map sub_term rename];rewrite read_datum,scalar_datum;f_equal;f_equal;f_equal;apply map_ext;intro a;now rewrite read_datum,scalar_datum. Qed.
Lemma arrived s:ready(fst s)->equivalent(shell s)(drawing s).
Proof. destruct s as [h k];destruct h;cbn [fst ready];intros H;try exact(RAMPortGraph.same _);
 first[destruct m;try contradiction;apply circuit_shell|destruct s;try contradiction;destruct g;try contradiction;rewrite scalar_shell;constructor]. Qed.
Lemma result_graph x k:drawing(PRAMWireControl.returned x,k)=equation(node(j RAMPortGenerator.returned)[read_data x])(cont k).
Proof. unfold drawing,shell,graft;cbn [surface host fst snd value place sub_graph rename sub_term map];now rewrite read_datum. Qed.
Lemma scalar_result x k:drawing(@scalar physical_machine(finished x),k)=equation(node(j scalar_value)[read_data x])(node(j scalar_exit)[cont k]).
Proof. unfold drawing,RAMPortScalarForeign.graph_of,graft;cbn [image result place sub_graph rename sub_term map];rewrite scalar_datum;reflexivity. Qed.
Definition enter s x:=shell(PRAMWireControl.call s x,[]).
Lemma enter_shape s x:enter s x=match s with both _ _|PRAMGeneratorMachine.append|choice _ _|iterate _=>
 equation(read_data x)(node(j(desk(beginning s)))[o])|_=>equation(node(j(RAMPortGenerator.data E))[])(node(j(desk(beginning s)))[read_data x;o])end.
Proof. unfold enter,shell,graft;destruct s;cbn [surface host RAMPortGenerator.invoke demand fst snd frame_tail fold_right place sub_graph rename sub_term map List.app];rewrite read_datum;reflexivity. Qed.
End Runtime.
