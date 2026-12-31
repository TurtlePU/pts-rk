From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetInput NetPortSymbols NetCircuitSymbols NetCircuit NetDispatcher NetDispatchCompiled NetDispatchSites
 PRAMSourceTape PRAMState PRAMCircuitRules PRAMPortData PRAMCodeTag PRAMCompileAlphabet PRAMCompileAndTag PRAMVerifierBase PRAMActivePair
 RAMPortGenerator RAMPortGraph RAMPortInjection RAMSourceApplicationRules.
Import ListNotations.
Set Universe Polymorphism.
Definition data_symbol h:=gen(RAMPortGenerator.data h).
Definition full {A:Set} t:RAMPortGraph.term PRAMVerifierBase.symbol A:=PRAMPortData.datum data_symbol(fun _=>node(data_symbol E)[])t.
Definition empty {A:Set}:RAMPortGraph.term PRAMVerifierBase.symbol A:=node(data_symbol E)[].
Definition cons {A:Set}(a b:RAMPortGraph.term PRAMVerifierBase.symbol A):=node(data_symbol C)[a;b].
Definition start {A:Set}(ps extra tape o:RAMPortGraph.term PRAMVerifierBase.symbol A):=
 equation(node(compiler Pulse)[])(node(compiler(Desk NetDispatchCompiled.command(NetDispatchSites.launch another)))
 [cons empty(cons ps(cons extra(cons tape empty)));node(compiler(Tag Start))[o]]).
Definition value {A:Set}p:RAMPortGraph.term PRAMVerifierBase.symbol A:=
 rename gen(RAMPortGenerator.code(fun _=>node(RAMPortGenerator.data E)[])p).
Definition result {A:Set}p(o:RAMPortGraph.term PRAMVerifierBase.symbol A):=equation(node(compiler(Tag Tagged))[value p])o.
Local Abbreviation world roots:=(PRAMActivePair.path PRAMVerifierBase.positive(PRAMVerifierBase.table roots)).
Lemma data_plug {A:Set} t(o:RAMPortGraph.term PRAMVerifierBase.symbol A):
 sub_term(fun _:Datatypes.unit=>o)(rename compiler(PRAMCompileAndTag.data t))=full t.
Proof. unfold PRAMCompileAndTag.data,full;rewrite data_renamed,PRAMPortData.mapped;reflexivity. Qed.
Lemma open_start {A:Set} ps e t(o:RAMPortGraph.term PRAMVerifierBase.symbol A):
 sub_graph(fun _:Datatypes.unit=>o)(place compiler(PRAMCompileAndTag.input ps e t(var tt)))=start(full ps)(full e)(full t)o.
Proof. unfold PRAMCompileAndTag.input,start;cbn [place rename sub_graph sub_term map];rewrite data_plug;reflexivity. Qed.
Lemma word {A:Set} xs(o:RAMPortGraph.term PRAMVerifierBase.symbol A):
 sub_term(fun _:Datatypes.unit=>o)(rename compiler(rename Tag(PRAMCodeTag.raw(fun _=>node(PRAMCodeTag.Data E)[])(stream xs))))=
 rename gen(@RAMPortGenerator.datum A(fun _=>node(RAMPortGenerator.data E)[])(stream xs)).
Proof. unfold PRAMCodeTag.raw,RAMPortGenerator.datum;rewrite !data_renamed,PRAMPortData.mapped;reflexivity. Qed.
Lemma typed {A:Set}p(o:RAMPortGraph.term PRAMVerifierBase.symbol A):
 sub_term(fun _:Datatypes.unit=>o)(rename compiler(PRAMCompileAndTag.value p))=value p.
Proof. induction p as [g|p L q R|p L q R];unfold PRAMCompileAndTag.value,value in *;
 cbn [PRAMCodeTag.program RAMPortGenerator.code rename sub_term map];rewrite ?L,?R;try reflexivity;
 destruct g;cbn [map];rewrite ?word;reflexivity. Qed.
Lemma open_result {A:Set} p(o:RAMPortGraph.term PRAMVerifierBase.symbol A):
 sub_graph(fun _:Datatypes.unit=>o)(place compiler(PRAMCompileAndTag.result p(var tt)))=result p o.
Proof. unfold result,PRAMCompileAndTag.result;cbn [place rename sub_graph sub_term map];now rewrite typed. Qed.
Theorem run {A:Set} roots ports extra cs h w(o:RAMPortGraph.term PRAMVerifierBase.symbol A):Forall(fun c=>destination c<ports)cs->
 exists n,world roots(start(full(port_node ports))(full(port_node extra))(full(commands cs))o)n
 (result(NetInput.application ports h extra w cs 334)o) /\ n<=PRAMCompileAndTag.charge ports extra cs.
Proof. intro Fit;destruct(PRAMCompileAndTag.executable ports extra cs h w (@var PRAMCompileAlphabet.symbol Datatypes.unit tt)Fit)as [n [P N]];
 pose proof(inject compiler _ _ _ _ PRAMVerifierBase.compiler_polar(PRAMVerifierBase.compiler_rule roots)_ _ _ P)as Link;
 pose proof(connect _ _ (fun _:Datatypes.unit=>o) _ _ _ Link)as End;rewrite open_start,open_result in End;exists n;auto. Qed.
