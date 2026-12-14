From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetCircuit NetControl NetGates NetCircuitSymbols NetCircuitGraph NetCircuitPortTable NetCircuitTopology NetCircuitBox NetPortSymbols NetPortNative NetPortVerifier NetHostTemplates NetPortTravel PRAMPortData PRAMGeneratorMachine PRAMCodeTag PRAMCompileAlphabet PRAMCompileAndTag PRAMActivePair RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortBox RAMPortForeign NetNativeLocal NetNativeRules NetPhysicalCircuit.
Import ListNotations NetPortVerifier NetHostTemplates.
Set Universe Polymorphism.
Section Run.
Variables(p q:script)(c:nat).
Context {A:Set}.
Local Abbreviation sym:=NetPortVerifier.symbol.
Local Abbreviation tok:= (term sym A).
Local Abbreviation go:=(walk NetPortVerifier.positive(NetPortVerifier.table p q c)).
Definition pair_node(x y:tok):=node(data C)[x;y].
Definition end_node:tok:=node(data E)[].
Definition val(x k:tok):=equation(node(circuit NetCircuitSymbols.Value)[x])k.
Definition balance(x o:tok):=val x(node(Host start)[o]).
Definition launch(pc x k:tok):=equation pc(node(circuit Apply)[x;k]).
Definition copy_in(raw o:tok):=launch(node(label_at p q copy)[])raw(node(Host after_copy)[o]).
Definition count_in(raw again o:tok):=launch(node(label_at p q count)[])again(node(Host after_count)[raw;o]).
Definition normalize(raw x o:tok):=equation x(node(label_at p q reverse)[end_node;node(label_at p q trim)[node(Host parameters)[raw;o]]]).
Definition script_call b(x k:tok):=if peeks(entry p q b)then equation x(node(label_at p q(generate b))[k])else equation end_node(node(label_at p q(generate b))[x;k]).
Definition params(raw x o:tok):=script_call false(pair_node(pair_node x end_node)end_node)(node(Host source)[raw;o]).
Definition source_code(raw x o:tok):=script_call true(pair_node x end_node)(node(Host receive_source)[raw;o]).
Definition returned(x k:tok):=equation(node(label_at p q generated)[x])k.
Definition load_program(ps e tape raw o:tok):=equation(node(label_at p q pulse)[])(node(label_at p q compile)[pair_node end_node(pair_node ps(pair_node e(pair_node tape end_node)));node(label_at p q translate)[node(Host execute)[raw;o]]]).
Definition code_done(pc raw o:tok):=equation(node(label_at p q tagged)[pc])(node(Host execute)[raw;o]).
Definition checked(pc raw o:tok):=launch pc raw(node(Host finish)[o]).
Ltac hit:=apply NetPortTravel.one, RAMPortTrace.firing;reflexivity.
Lemma started raw o:go(balance raw o)1 1(copy_in raw o). Proof. hit. Qed.
Lemma copied raw again o:go(val(pair_node raw again)(node(Host after_copy)[o]))2 2(count_in raw again o).
Proof. change 2 with(1+1);eapply NetPortTravel.link;[apply NetPortTravel.one;apply RAMPortTrace.firing;reflexivity|hit]. Qed.
Lemma counted raw x o:go(val x(node(Host after_count)[raw;o]))1 1(normalize raw x o). Proof. hit. Qed.
Lemma trimmed_run raw x o:go(equation(node(label_at p q trimmed)[x])(node(Host parameters)[raw;o]))1 1(params raw x o).
Proof. unfold params,script_call;destruct p;hit. Qed.
Lemma prepared raw x o:go(returned x(node(Host source)[raw;o]))1 1(source_code raw x o). Proof. unfold source_code,returned,script_call;destruct q;hit. Qed.
Lemma parsed raw ps e tape o:go(returned(pair_node ps(pair_node e(pair_node tape end_node)))(node(Host receive_source)[raw;o]))5 5(load_program ps e tape raw o).
Proof. change 5 with(1+(1+(1+(1+1))));do 4(eapply NetPortTravel.link;[hit|]);hit. Qed.
Lemma compiled pc raw o:go(code_done pc raw o)1 1(checked pc raw o). Proof. hit. Qed.
Lemma finished x o:go(val x(node(Host finish)[o]))1 1(equation x o). Proof. hit. Qed.
End Run.
