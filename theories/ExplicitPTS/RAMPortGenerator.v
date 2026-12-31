From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit NetPortSymbols NetCircuitSymbols NetCircuitPortTable PRAMProgram PRAMGeneratorMachine PRAMWireControl PRAMStaticSites PRAMGeneratorRules PRAMPortData RAMGeneratorBridge RAMScalarRules RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortFusion RAMPortScalar RAMPortScalarRun.
Import ListNotations.
Set Universe Polymorphism.
Inductive symbol:=common(s:NetCircuitSymbols.symbol)|scalar_value|scalar_action(c:RAMScalarRules.control)|callback(r:reply)|returned
 |desk(e:PRAMGeneratorRules.entry)|unwind(e:PRAMGeneratorRules.entry)|circuit_exit|scalar_exit.
Definition scalar_symbol s:=match s with Core q=>common(NetCircuitSymbols.Native q)|Value=>scalar_value|Action c=>scalar_action c|Callback r=>callback r end.
Definition scalar_view s:=match s with common(NetCircuitSymbols.Native n)=>Some(Core n)|scalar_value=>Some Value|scalar_action c=>Some(Action c)|callback r=>Some(Callback r)|_=>None end.
Definition peek c:=match c with return_value|return_join=>true|_=>false end.
Definition waiting c:=match c with return_after _|return_right _|return_left|return_value|return_join|return_again _=>true|_=>false end.
Definition positive s:=match s with common q=>NetCircuitSymbols.positive q|scalar_value|returned=>true|_=>false end.
Definition aux s:=match s with common q=>NetCircuitSymbols.aux q|scalar_action c=>S(controls c)|callback r=>S(reply_ports r)
 |desk c=>S(inputs c)|unwind c=>if peek c then S(inputs c)else inputs c|_=>1 end.
Definition data h:=common(NetCircuitSymbols.Native(Data h)).
Definition datum {A:Set}(f:nat->term symbol A):=PRAMPortData.datum data f.
Fixpoint code {A:Set}(f:nat->term symbol A)(p:NetCircuit.code):term symbol A:=node(common(NetCircuitSymbols.Code(PRAMCircuitRules.symbol p)))
 (match p with Seq p q|Par p q=>[code f p;code f q]|Op(Literal xs)|Op(BroadcastWord xs)=>[datum f(NetBits.stream xs)]|_=>[]end).
Definition value {A:Set}(x o:term symbol A):=equation(node returned[x])o.
Definition demand {A:Set} c(x:term symbol A)xs o:=equation x(node(desk c)(xs++[o])).
Definition invoke {A:Set} p(x o:term symbol A):=match p with both _ _|PRAMGeneratorMachine.append|choice _ _|iterate _=>demand(beginning p)x[]o
 |_=>demand(beginning p)(node(data E)[])[x]o end.
Definition scalar_start {A:Set} op(x o:term symbol A):=let k:=node scalar_exit[o] in match op with
 |half|bit_depth=>equation x(node(scalar_action(RAMScalarRules.start op))[k])|_=>equation(node(data E)[])(node(scalar_action(RAMScalarRules.start op))[x;k])end.
Definition start {A:Set}(f:nat->term symbol A)op args o:=match op,args with
 |PRAMGeneratorRules.answer,[x]=>value(datum f x)o|PRAMGeneratorRules.invoke p,[x]=>invoke p(datum f x)o
 |native_job c,[x]=>equation(code f c)(node(common NetCircuitSymbols.Apply)[datum f x;node circuit_exit[o]])
 |scalar_job n,[x]=>scalar_start n(datum f x)o|PRAMGeneratorRules.lookup j,[x]=>demand(seeking j)(datum f x)[]o
 |gather_output,[x;y;b]=>demand collecting(datum f x)[datum f y;datum f b]o|restore_output,[x;y]=>demand restoring(datum f x)[datum f y]o
 |choice_output p q,[x;y]=>demand(choosing p q)(datum f x)[datum f y]o|loop_output p,[x;y]=>demand(iterating p)(datum f x)[datum f y]o|_,_=>empty end.
Definition frame_site k:=match k with after p=>return_after p|right_operand p _=>return_right p|left_value _=>return_left|substitute _=>return_value|restore_join _ _=>return_join|next_iteration p _=>return_again p end.
Definition frame_tail {A:Set}(f:nat->term symbol A)(ks:list frame)(o:term symbol A):=fold_right(fun k tail=>node(unwind(frame_site k))(map(datum f)(spine k [])++[tail]))o ks.
Definition launch {A:Set}(f:nat->term symbol A)(r:instruction)o:=let '(n,args,ks):=r in start f n args(frame_tail f ks o).
Definition symbols_in roots:=flat_map PRAMStaticSites.sites roots.
Definition from_script p:= [beginning p;iterating p;return_after p;return_right p;return_again p]++match p with select j=>[seeking j]|_=>[]end.
Definition entries roots:=let ss:=symbols_in roots in [collecting;restoring;return_left;return_value;return_join]++flat_map from_script ss++flat_map(fun p=>map(choosing p)ss)ss.
Definition tdec(x y:tree):{x=y}+{x<>y}. Proof. decide equality;auto using Nat.eq_dec,Bool.bool_dec. Defined.
Definition odec(x y:opcode):{x=y}+{x<>y}. Proof. decide equality. Defined.
Definition gdec(x y:NetCircuit.gate):{x=y}+{x<>y}. Proof. decide equality;try(apply list_eq_dec,Bool.bool_dec);repeat decide equality. Defined.
Definition cdec(x y:NetCircuit.code):{x=y}+{x<>y}. Proof. decide equality;apply gdec. Defined.
Definition sdec(x y:script):{x=y}+{x<>y}. Proof. decide equality;auto using cdec,odec,tdec,Nat.eq_dec. Defined.
Definition edec(x y:PRAMGeneratorRules.entry):{x=y}+{x<>y}. Proof. decide equality;auto using sdec,Nat.eq_dec. Defined.
Definition known roots e:=if in_dec edec e(entries roots)then true else false.
Definition output roots c h:=if known roots c then option_map(fun r=>launch var r(var(NetWords.arity h+inputs c)))(PRAMGeneratorRules.rule c h)else None.
Definition resume roots c:=if waiting c&&known roots c then
 if peek c then Some(demand c(var 0)(map var(seq 1(inputs c)))(var(S(inputs c)))) else output roots c E else None.
Definition table roots p n:option(graph symbol nat):=match p,n with
 |common a,common b=>option_map(place common)(NetCircuitPortTable.table a b)
 |common(NetCircuitSymbols.Native(Data h)),desk c=>output roots c h
 |returned,unwind c=>resume roots c
 |common NetCircuitSymbols.Value,circuit_exit|scalar_value,scalar_exit=>Some(value(var 0)(var 1))
 |_,_=>match scalar_view p,scalar_view n with Some a,Some b=>option_map(place scalar_symbol)(RAMPortScalar.table a b)|_,_=>None end end.
Definition names roots:=map common NetCircuitSymbols.names++map scalar_symbol RAMPortScalar.symbols++[returned;circuit_exit;scalar_exit]++map desk(entries roots)++map unwind(entries roots).
Lemma common_rule roots p n:table roots(common p)(common n)=option_map(place common)(NetCircuitPortTable.table p n). Proof. destruct p;try destruct s;reflexivity. Qed.
Lemma scalar_rule roots p n:table roots(scalar_symbol p)(scalar_symbol n)=option_map(place scalar_symbol)(RAMPortScalar.table p n).
Proof. destruct p as [p| |c|r],n as [n| |c'|r'];try solve[destruct p;reflexivity|destruct n;reflexivity|reflexivity].
 cbn [scalar_symbol];rewrite common_rule,NetCircuitPortTable.internal,RAMPortScalarRun.installed;destruct(NetPortNative.table p n);cbn;[f_equal;rewrite !RAMPortFusion.place_twice;reflexivity|reflexivity]. Qed.
