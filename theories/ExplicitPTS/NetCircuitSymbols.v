From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit NetPortSymbols NetPortNative PRAMCircuitRules PRAMCircuitLocal RAMPortGraph RAMPortAlgebra RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Inductive symbol:=Native(s:NetPortSymbols.symbol)|Code(o:PRAMCircuitRules.op)|Value|Apply|Split|Then|JoinFirst|JoinSecond|Receive(o:NetCircuit.output).
Definition code_ports op:=match op with sequence|PRAMCircuitRules.parallel=>2|literal|broadcast=>1|_=>0 end.
Definition aux s:=match s with Native n=>NetPortSymbols.aux n|Code o=>code_ports o|Value|Receive _=>1|Split=>3|_=>2 end.
Definition positive s:=match s with Native n=>NetPortNative.positive n|Code _|Value=>true|_=>false end.
Definition names:=map Native NetPortSymbols.names++map Code PRAMCircuitLocal.codes++[Value;Apply;Split;Then;JoinFirst;JoinSecond;Receive One;Receive Two].
Lemma codes_complete x:In x PRAMCircuitLocal.codes. Proof. destruct x;try destruct f;try destruct op;vm_compute;repeat first[left;reflexivity|right]. Qed.
Lemma finite s:In s names. Proof. destruct s;unfold names;repeat rewrite in_app_iff;try solve[left;apply in_map,NetPortSymbols.finite|right;left;apply in_map,codes_complete|right;right;cbn;tauto|destruct o;right;right;cbn;tauto]. Qed.
Fixpoint datum {A:Set}(f:nat->RAMPortGraph.term symbol A)(t:tree):RAMPortGraph.term symbol A:=match t with Wire i=>f i|Nil=>node(Native(Data E))[]|Blank=>node(Native(Data B))[]|NetWords.Bit b t=>node(Native(Data(Digit b)))[datum f t]
 |Leaf x=>node(Native(Data L))[datum f x]|Fork l r=>node(Native(Data F))[datum f l;datum f r]|Cell a b=>node(Native(Data C))[datum f a;datum f b]
 |LeftFrame a b=>node(Native(Data KL))[datum f a;datum f b]|RightFrame a b c=>node(Native(Data KR))[datum f a;datum f b;datum f c]|LastFrame x=>node(Native(Data KD))[datum f x]end.
Fixpoint program {A:Set}(f:nat->RAMPortGraph.term symbol A)(p:NetCircuit.code):RAMPortGraph.term symbol A:=node(Code(PRAMCircuitRules.symbol p))(match p with Seq a b|Par a b=>[program f a;program f b]
 |Op(BroadcastWord bits)|Op(Literal bits)=>[datum f(NetBits.stream bits)]|_=>[]end).
Lemma foreign {A:Set}(f:nat->RAMPortGraph.term NetPortSymbols.symbol A)t:rename Native(cell f t)=datum(fun i=>rename Native(f i))t.
Proof. induction t;cbn [rename cell datum map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma sub_data {A B:Set}(f:nat->RAMPortGraph.term symbol A)(g:A->RAMPortGraph.term symbol B)t:sub_term g(datum f t)=datum(fun i=>sub_term g(f i))t.
Proof. induction t;cbn [sub_term datum map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma sub_code {A B:Set}(f:nat->RAMPortGraph.term symbol A)(g:A->RAMPortGraph.term symbol B)p:sub_term g(program f p)=program(fun i=>sub_term g(f i))p.
Proof. induction p;cbn [program sub_term map];rewrite ?IHp1,?IHp2;try reflexivity;destruct g0;cbn [program sub_term map];rewrite ?sub_data;reflexivity. Qed.
