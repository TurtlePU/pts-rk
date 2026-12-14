From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetInput NetCircuit NetCircuitSymbols NetCircuitGraph NetPortVerifier NetPortTravel NetPortHostRun NetPortEngines NetHostTemplates PRAMProgram PRAMState PRAMStencilScript PRAMSourceTape PRAMCodeTagRun PRAMScriptAssembly PRAMPatternRules RAMSourceSize PRAMPortData PRAMActivePair PRAMCompiledLocal PRAMCompileAlphabet PRAMCompileAndTag PRAMVerifierExecutable PRAMVerifierBase PRAMGeneratorMachine RAMSourceApplicationRules RAMSourceContexts RAMGeneratorBridge RAMPortGenerator RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
Import ListNotations NetPortHostRun NetPortEngines.
Set Universe Polymorphism.
Section Compile.
Variables(p q:script)(c:nat).
Context {A:Set}(f:nat->A).
Local Abbreviation actual:=(NetPortVerifier.table p q c).
Local Abbreviation go:=(NetPortTravel.walk NetPortVerifier.positive actual).
Lemma same_payload x(g:nat->term NetPortVerifier.symbol A):wires x=[]->PRAMPortData.datum NetPortVerifier.data g x=payload f x.
Proof. intro H;apply agreement;intros i I;rewrite H in I;contradiction. Qed.
Lemma source_plug x(o:term NetPortVerifier.symbol A):wires x=[]->sub_term(fun _:Datatypes.unit=>o)(rename Base(PRAMVerifierExecutable.full x))=payload f x.
Proof. intro H;unfold PRAMVerifierExecutable.full;rewrite data_renamed,mapped;apply same_payload,H. Qed.
Lemma literal_plug xs(o:term NetPortVerifier.symbol A):sub_term(fun _:Datatypes.unit=>o)(rename Base(rename PRAMVerifierBase.gen (RAMPortGenerator.datum(fun _=>node(RAMPortGenerator.data E)[])(stream xs))))=payload f(stream xs).
Proof. unfold RAMPortGenerator.datum;rewrite !data_renamed,mapped;apply same_payload,word_closed. Qed.
Lemma code_plug pc(o:term NetPortVerifier.symbol A):sub_term(fun _:Datatypes.unit=>o)(rename Base(PRAMVerifierExecutable.value pc))=program f pc.
Proof. induction pc as [g|u U v V|u U v V];unfold PRAMVerifierExecutable.value,NetPortEngines.program in *;cbn [NetCircuitGraph.code NetCircuitSymbols.program RAMPortGenerator.code rename sub_term map];rewrite ?U,?V;try reflexivity;destruct g;cbn [map];try reflexivity;rewrite literal_plug;f_equal;f_equal;symmetry;apply raw_circuit. Qed.
Lemma source_input ps e cs raw o:
 sub_graph(fun _:Datatypes.unit=>node(Host NetHostTemplates.execute)[raw;o])(place Base(PRAMVerifierExecutable.start(PRAMVerifierExecutable.full(port_node ps))(PRAMVerifierExecutable.full(port_node e))(PRAMVerifierExecutable.full(commands cs))(var tt)))=
 load_program p q(payload f(port_node ps))(payload f(port_node e))(payload f(commands cs))raw o.
Proof. unfold PRAMVerifierExecutable.start,PRAMVerifierExecutable.cons,PRAMVerifierExecutable.empty;cbn [place rename sub_graph sub_term map];rewrite !source_plug by(apply PRAMPatternRules.closed_wires;auto using PRAMScriptAssembly.port_copy,RAMSourceSize.all_shape);reflexivity. Qed.
Lemma source_result pc raw o:
 sub_graph(fun _:Datatypes.unit=>node(Host NetHostTemplates.execute)[raw;o])(place Base(PRAMVerifierExecutable.result pc(var tt)))=code_done p q(program f pc)raw o.
Proof. unfold PRAMVerifierExecutable.result;cbn [place rename sub_graph sub_term map];rewrite code_plug;reflexivity. Qed.
Lemma physical (x y:graph NetPortVerifier.symbol A)n:PRAMActivePair.path NetPortVerifier.positive actual x n y->go x n n y.
Proof. induction 1;[constructor;constructor|eapply NetPortTravel.advance with(w:=1);[apply PRAMActivePair.single,H|exact IHpath]]. Qed.
Theorem compiled ps e cs h w raw o:Forall(fun x=>destination x<ps)cs->exists n,
 go(load_program p q(payload f(port_node ps))(payload f(port_node e))(payload f(commands cs))raw o)n n(code_done p q(program f(NetInput.application ps h e w cs 334))raw o) /\ n<=PRAMCompileAndTag.charge ps e cs.
Proof. intro D;destruct(PRAMVerifierExecutable.run[p;q]ps e cs h w(@var PRAMVerifierBase.symbol Datatypes.unit tt)D)as [n [T N]];
 pose proof(inject Base PRAMVerifierBase.positive NetPortVerifier.positive (PRAMVerifierBase.table[p;q]) actual (fun _=>eq_refl)(inherited p q c)_ _ _ T)as P;pose proof(connect _ _ (fun _:Datatypes.unit=>node(Host NetHostTemplates.execute)[raw;o]) _ _ _ P)as F;rewrite source_input,source_result in F;exists n;split;auto using physical. Qed.
End Compile.
