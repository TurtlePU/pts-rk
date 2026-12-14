From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetGates NetCircuit NetPhysicalCircuit NetNativeRules NetNativeLocal NetPortSymbols NetPortNative NetPortDrawing NetCircuitSymbols NetCircuitPortTable NetCircuitGraph NetCircuitTopology NetCircuitBox NetPortVerifier NetHostTemplates NetPortHostRun NetPortTravel RAMPortExposure PRAMPortData PRAMGeneratorMachine RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortBox.
Import ListNotations.
Set Universe Polymorphism.
Definition payload {A:Set}(f:nat->A):=PRAMPortData.datum NetPortVerifier.data(fun i=>var(f i)).
Definition program {A:Set}(f:nat->A)pc:=rename circuit(NetCircuitGraph.code f pc).
Lemma raw_circuit {A:Set}(f:nat->A)x:rename circuit(NetCircuitGraph.data f x)=payload f x.
Proof. induction x;cbn [NetCircuitGraph.data NetCircuitSymbols.datum payload PRAMPortData.datum rename map]in *;rewrite ?IHx,?IHx1,?IHx2,?IHx3;reflexivity. Qed.
Lemma raw_native {A:Set}(f:nat->A)x:rename NetPortVerifier.native(NetPortNative.cell(fun i=>var(f i))x)=payload f x.
Proof. induction x;cbn [NetPortNative.cell payload PRAMPortData.datum rename map]in *;rewrite ?IHx,?IHx1,?IHx2,?IHx3;reflexivity. Qed.
Lemma circuit_begins {A:Set}(f:nat->A)pc raw o:equivalent(NetCircuitBox.box circuit f(Begin pc raw)o)(launch(program f pc)(payload f raw)o).
Proof. unfold NetCircuitBox.box;eapply across;[apply forward;unfold NetCircuitBox.body;rewrite boundary;apply current_output|];unfold NetCircuitBox.body,launch,program;cbn [NetCircuitGraph.machine NetCircuitPortTable.launch place rename sub_graph sub_term map];rewrite <-data_raise,<-code_raise,!raise_port,!lowered,raw_circuit;constructor. Qed.
Section Engines.
Variables(p q:script)(c:nat).
Context {A:Set}(f:nat->A).
Local Abbreviation go:=(walk NetPortVerifier.positive(NetPortVerifier.table p q c)).
Theorem execute pc raw d v x o:NetCircuit.runs(Begin pc raw)d v x->go(launch(program f pc)(payload f raw)o)d v(val(payload f x)o).
Proof. intro R;pose proof(NetCircuitBox.evaluates circuit NetPortVerifier.positive(NetPortVerifier.table p q c)(fun _=>eq_refl)(circuit_table p q c)_ _ _ _ f o R eq_refl)as T;
 eapply NetPortTravel.rewire;[apply NetPortTravel.travel,T|apply back,circuit_begins|eapply across;[apply NetCircuitBox.exit_box|rewrite raw_circuit;constructor]]. Qed.
Lemma native_path t d v x o:NetControl.trace t d v x->typed t=true->RAMPortTrace.path NetPortVerifier.positive(NetPortVerifier.table p q c)(RAMPortBox.box NetPortVerifier.native f t o)d v(RAMPortBox.box NetPortVerifier.native f(Done x)o).
Proof. induction 1 as [out|t s d u w x Live Tick Trail IH];intro Sh;[constructor|];
 pose proof(RAMPortBox.native_box NetPortVerifier.native NetPortVerifier.positive(NetPortVerifier.table p q c)(fun _=>eq_refl)(native_table p q c)f t o Sh Live)as R;pose proof(NetNativeLocal.functional t Sh)as E;pose proof(NetNativeLocal.preserved t Sh)as P;rewrite E,Tick in R,P;econstructor;[exact R|exact(IH P)]. Qed.
Lemma begin_trim raw x o:equivalent(RAMPortBox.box NetPortVerifier.native f(cell_operation Normalize x)(node(Host parameters)[raw;o]))(normalize p q raw(payload f x)o).
Proof. unfold RAMPortBox.box;eapply across;[apply forward,RAMPortBox.names_out|];unfold RAMPortBox.body;cbn [cell_operation drawing place rename sub_graph sub_term map post_slots List.app];change(fun j=>@var NetPortSymbols.symbol _ (Some(f j)))with(fun j=>raise(@var NetPortSymbols.symbol _ (f j)));rewrite (@RAMPortExposure.raised_cell A (fun i=>var(f i)) x),raise_port,lowered,raw_native;constructor. Qed.
Theorem trim raw x d v y o:NetControl.trace(cell_operation Normalize x)d v[y]->go(normalize p q raw(payload f x)o)d v(equation(node(label_at p q trimmed)[payload f y])(node(Host parameters)[raw;o])).
Proof. intro H;pose proof(native_path _ _ _ _ (node(Host parameters)[raw;o]) H eq_refl)as T;eapply NetPortTravel.rewire;[apply NetPortTravel.travel,T|apply back,begin_trim|eapply across;[apply RAMPortBox.forward_reply|cbn [map];rewrite raw_native;constructor]]. Qed.
End Engines.
