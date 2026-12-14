From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetInput NetCircuit NetDispatcher NetDispatchCompiled NetDispatchSites
 PRAMState PRAMSourceTape PRAMPatternRules PRAMCodePattern PRAMCodeCost PRAMCodeTag PRAMCodeTagRun
 PRAMCompiledLocal PRAMPortData PRAMPortDispatch PRAMPortCompileRun PRAMCompileAlphabet PRAMActivePair RAMSourceApplicationRules RAMPortGraph RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Definition empty_word {A:Set}:RAMPortGraph.term PRAMCompileAlphabet.symbol A:=node(Tag(PRAMCodeTag.Data E))[].
Definition data {A:Set}:tree->RAMPortGraph.term PRAMCompileAlphabet.symbol A:=datum(fun h=>Tag(PRAMCodeTag.Data h))(fun _=>empty_word).
Definition input {A:Set} ps extra tape(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):=
 equation(node Pulse[])(node(Desk NetDispatchCompiled.command(launch another))[data(start_node ps extra tape);node(Tag Start)[o]]).
Definition value {A:Set}(p:code):RAMPortGraph.term PRAMCompileAlphabet.symbol A:=rename Tag(PRAMCodeTag.program(fun _=>node(PRAMCodeTag.Data E)[])p).
Definition result {A:Set}p(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):=equation(node(Tag Tagged)[value p])o.
Local Abbreviation route:= (PRAMActivePair.path PRAMCompileAlphabet.positive PRAMCompileAlphabet.table).
Definition ignored {U:Set}(i:nat):RAMPortGraph.term U Datatypes.unit:=var tt.
Lemma packet {U:Set}(i:U->PRAMCompileAlphabet.symbol)(D:head->U){A:Set}t(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):
 (forall h,i(D h)=Tag(PRAMCodeTag.Data h))->wires t=[]->
 sub_term(fun _:Datatypes.unit=>o)(rename i(datum D ignored t))=data t.
Proof. intros Heads Closed;rewrite data_renamed,PRAMPortData.mapped;unfold data;induction t;
 cbn [datum wires]in *;try discriminate;rewrite ?Heads;try reflexivity;
 repeat match goal with H:_++_=[]|-_=>apply app_eq_nil in H as [? ?]end;
 rewrite ?IHt,?IHt1,?IHt2,?IHt3 by assumption;reflexivity. Qed.
Lemma source_start {A:Set} ps e tape(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):wires(start_node ps e tape)=[]->
 sub_graph(fun _:Datatypes.unit=>node(Tag Start)[o])(place compiler(frame ignored(initial ps e tape)(var tt)))=input ps e tape o.
Proof. intro H;unfold input;cbn [initial frame PRAMDispatchSubstitution.roots NetDispatchSites.site PRAMDispatchTemplates.pending place rename sub_graph sub_term map List.app];unfold cells;
 rewrite(packet compiler PRAMPortDispatch.Data _ _(fun _=>eq_refl) H);reflexivity. Qed.
Definition passed {A:Set}t(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):=equation(node(Tag Ready)[data t])(node(Tag Start)[o]).
Lemma source_end {A:Set} p(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):
 sub_graph(fun _:Datatypes.unit=>node(Tag Start)[o])(place compiler(frame ignored(finished(encode p))(var tt)))=passed(encode p)o.
Proof. unfold passed,frame,cells;cbn [place rename sub_graph sub_term map];rewrite(packet compiler PRAMPortDispatch.Data _ _(fun _=>eq_refl)(code_wires p));reflexivity. Qed.
Lemma reader_start {A:Set} p(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):
 sub_graph(fun _:Datatypes.unit=>o)(place Tag(equation(node Ready[PRAMCodeTag.raw ignored(encode p)])(node Start[var tt])))=passed(encode p)o.
Proof. unfold passed,PRAMCodeTag.raw;cbn [place rename sub_graph sub_term map];rewrite(packet Tag PRAMCodeTag.Data _ _(fun _=>eq_refl)(code_wires p));reflexivity. Qed.
Lemma word_closed bs:wires(stream bs)=[]. Proof. induction bs;cbn;auto. Qed.
Lemma placed_code {A:Set} p(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):sub_term(fun _:Datatypes.unit=>o)(rename Tag(PRAMCodeTag.program ignored p))=value p.
Proof. induction p as [g|p L q R|p L q R];unfold value in *;cbn [PRAMCodeTag.program rename sub_term map];rewrite ?L,?R;try reflexivity.
 destruct g;cbn [map PRAMCodeTag.raw];try reflexivity;
 unfold PRAMCodeTag.raw;rewrite(packet Tag PRAMCodeTag.Data _ _(fun _=>eq_refl)(word_closed _)),data_renamed;reflexivity. Qed.
Lemma reader_end {A:Set} p(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):
 sub_graph(fun _:Datatypes.unit=>o)(place Tag(equation(node Tagged[PRAMCodeTag.program ignored p])(var tt)))=result p o.
Proof. unfold result;cbn [place rename sub_graph sub_term map];now rewrite placed_code. Qed.
Definition charge ports extra cs:=allowance ports extra cs+
 (1+30*(ports+extra+NetWords.agents(commands cs)+10+allowance ports extra cs*PRAMCodeCost.growth)).
Theorem executable {A:Set} ports extra cs h w(o:RAMPortGraph.term PRAMCompileAlphabet.symbol A):Forall(fun c=>destination c<ports)cs->
 exists n,route(input(port_node ports)(port_node extra)(commands cs)o)n(result(NetInput.application ports h extra w cs 334)o) /\n<=charge ports extra cs.
Proof. intro D;destruct(PRAMCompiledLocal.application ports extra cs h w D)as [r[R B]];pose proof(direct_run _ _ _ ignored(var tt)R)as C;
 pose proof(inject compiler _ _ _ _ compiler_polar compiler_rule _ _ _ C)as C';
 pose proof(connect _ _ (fun _:Datatypes.unit=>node(Tag Start)[o]) _ _ _ C')as Ready;
 rewrite source_start in Ready by apply no_wires_start;rewrite source_end in Ready;
 set(p:=NetInput.application ports h extra w cs 334);pose proof(PRAMCodeTagRun.physical _ _ _(PRAMCodeTagRun.from_compiler ignored p(var tt)))as G;
 pose proof(inject Tag _ _ _ _ tag_polar tag_rule _ _ _ G)as G';pose proof(connect _ _ (fun _:Datatypes.unit=>o) _ _ _ G')as Done;
 rewrite reader_start,reader_end in Done;exists(r+S(PRAMCodeTagRun.cost p));split;[eapply PRAMActivePair.append;[exact Ready|exact Done]|].
 unfold charge;apply Nat.add_le_mono;[exact B|apply full_cost,D]. Qed.
