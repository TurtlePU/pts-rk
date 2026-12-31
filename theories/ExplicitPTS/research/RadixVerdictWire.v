From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixScatterNextLinearTrace RadixScatterNextFlatten.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive kind:Set:=Query|Length.
(** These four positive nodes are the physical interface for the ordinary
    operand selector. Numerals use the original little-endian memory alphabet. *)
Inductive dat:Set:=Nil|Cell|Guard|Window|RawEnd|RawBit(b:bool)|GaugeEnd|GaugeBit
 |End|Bit(b:bool)|Single|Branch|QLeaf|QFork|Cend|Address|Datum|Check|Finish.
Inductive reply:Set:=Counted|Word|Measured|Sized|Blanked|Converted|Index|Rows|Packet(live:bool)
 |DataPlan|FinalPlan|Packed.
Inductive phase:Set:=Count|Restore|Inc|Carry|Push|Measure|PutSize|CountReturn|Starting
 |Scan|NextWord|GrabLeft|GrabRight|Rejoin|Last|CopyInc(c:bool)|HomePop(old carry:bool)
 |Root|GotLengthGuard|GotLengthWindow|Blank|BlankPop|JoinGuard|JoinWindow|Ordinal(tag:bool)
 |Resize|TakeBit(b:bool)|Back(b:bool)|Pad|Trim|PadPop|DropIndex
 |Take(k:kind)|Height(k:kind)|Left(k:kind)|Right(k:kind)(full:bool)
 |StartP|Queries|Lengths|NoQueries|NoLengths|Toss|DatumPlan|DatumPop|HaveDatum|AddrPlan|AddrPop|HavePlan|HomePlan|HomeState|FinishHome.
Inductive symbol:Set:=D(d:dat)|R(x:reply)|C(p:phase).
Definition pos k:=match k with D Check|D Finish|C _=>false|_=>true end.
Definition aux k:=match k with
 |D Nil|D RawEnd|D GaugeEnd|D End|D Cend=>0
 |D Guard|D(RawBit _)|D GaugeBit|D(Bit _)|D Address|D Datum=>1
 |D Window|D Single|D Branch|D QLeaf|D QFork|D Check=>2|D Cell=>3|D Finish=>5
 |R Counted|R Measured|R Sized|R Blanked|R DataPlan=>2|R Word=>1
 |R Converted=>4|R FinalPlan=>3|R Index=>3|R Rows=>4|R(Packet true)=>3|R(Packet false)=>2|R Packed=>3
 |C Count|C Inc|C Carry|C Measure|C PutSize|C(Back _)|C PadPop|C Blank|C BlankPop|C(CopyInc _)|C(HomePop _ _)|C DropIndex|C(Left _)|C DatumPlan|C DatumPop|C Toss|C HomePlan|C HomeState=>1
 |C Restore|C Resize|C(TakeBit _)|C Trim|C(Height _)|C Root|C Last|C StartP=>3|C Pad=>2
 |C Push|C Rejoin|C JoinWindow=>4
 |C CountReturn=>4|C Starting=>5|C Scan=>4|C NextWord|C GrabLeft|C GrabRight=>6
 |C GotLengthGuard=>2|C GotLengthWindow=>3|C JoinGuard=>3|C(Ordinal _)=>3
 |C(Take _)=>2|C(Right _ b)=>if b then 2 else 1
 |C Queries|C Lengths=>5|C NoQueries|C NoLengths=>7|C HaveDatum=>6|C AddrPlan=>2|C AddrPop=>1|C HavePlan=>6|C FinishHome=>8 end.
Definition d {A:Set}s(ts:list(term symbol A)):=node(D s)ts.
Definition r {A:Set}s(ts:list(term symbol A)):=node(R s)ts.
Definition c {A:Set}s(ts:list(term symbol A)):=node(C s)ts.
Definition v:=@var symbol nat.
Definition e {A:Set}:term symbol A:=d End[].
Definition bit {A:Set}b(t:term symbol A):=d(Bit b)[t].
Definition ge {A:Set}:term symbol A:=d GaugeEnd[].
Definition gb {A:Set}(t:term symbol A):=d GaugeBit[t].
Definition branch {A:Set}(l r:term symbol A):=d Branch[l;r].
Definition qfork {A:Set}(l r:term symbol A):=d QFork[l;r].
Definition lane {A:Set}(data_:term symbol A):=d Single[e;bit true data_].
Definition ac {A:Set}(t:term symbol A):=d Address[t].
Definition dc {A:Set}(t:term symbol A):=d Datum[t].
Definition joiner {A:Set} k(l r:term symbol A):=match k with Query=>qfork l r|Length=>branch l r end.
Definition small(p:symbol)(n:phase):option(graph symbol nat):= match p,n with
 |D Nil,Count=>Some(equation(r Counted[e;d Nil[]])(v 0))
 |D Cell,Count=>Some(equation(v 2)(c Count[c Restore[v 0;v 1;v 3]]))
 |R Counted,Restore=>Some(equation(v 0)(c Inc[c Push[v 2;v 3;v 1;v 4]]))
 |D End,Inc=>Some(equation(r Word[bit true e])(v 0))
 |D(Bit false),Inc=>Some(equation(r Word[bit true(v 0)])(v 1))
 |D(Bit true),Inc=>Some(equation(v 0)(c Inc[c Carry[v 1]]))
 |R Word,Carry=>Some(equation(r Word[bit false(v 0)])(v 1))
 |R Word,Push=>Some(equation(r Counted[v 0;d Cell[v 1;v 2;v 3]])(v 4))
 |D End,Measure=>Some(equation(r Measured[e;e])(v 0))
 |D(Bit _),Measure=>Some(equation(v 0)(c Measure[c PutSize[v 1]]))
 |R Measured,PutSize=>Some(equation(r Measured[bit false(v 0);bit true(v 1)])(v 2))
 |D GaugeEnd,Blank=>Some(equation(r Blanked[ge;e])(v 0))
 |D GaugeBit,Blank=>Some(equation(v 0)(c Blank[c BlankPop[v 1]]))
 |R Blanked,BlankPop=>Some(equation(r Blanked[gb(v 0);bit false(v 1)])(v 2))
 |D RawEnd,Resize=>Some(equation(v 0)(c Pad[v 1;v 2]))
 |D(RawBit z),Resize=>Some(equation(v 1)(c(TakeBit z)[v 0;v 2;v 3]))
 |D GaugeEnd,TakeBit _=>Some(equation(v 0)(c Trim[ge;v 1;v 2]))
 |D GaugeBit,TakeBit z=>Some(equation(v 1)(c Resize[v 0;v 2;c(Back z)[v 3]]))
 |D GaugeEnd,Pad=>Some(equation(r Sized[ge;v 0])(v 1))
 |D GaugeBit,Pad=>Some(equation(v 0)(c Pad[v 1;c PadPop[v 2]]))
 |R Sized,PadPop=>Some(equation(r Sized[gb(v 0);bit false(v 1)])(v 2))
 |R Sized,Back z=>Some(equation(r Sized[gb(v 0);bit z(v 1)])(v 2))
 |D RawEnd,Trim=>Some(equation(r Sized[v 0;v 1])(v 2))
 |D(RawBit _),Trim=>Some(equation(v 0)(c Trim[v 1;v 2;v 3]))
 |D End,CopyInc _=>Some(equation(r Index[e;e;e])(v 0))
 |D(Bit z),CopyInc carry=>Some(equation(v 0)(c(CopyInc(z&&carry))[c(HomePop z carry)[v 1]]))
 |R Index,HomePop z carry=>Some(equation(r Index[bit z(v 0);bit z(v 1);bit(xorb z carry)(v 2)])(v 3))
 |D End,DropIndex=>Some(equation(r Word[e])(v 0))
 |D(Bit _),DropIndex=>Some(equation(v 0)(c DropIndex[v 1]))
 |_,_=>None end.
Definition rows_table(p:symbol)(n:phase):option(graph symbol nat):= match p,n with
 |D Guard,Root=>Some(equation(v 0)(c Resize[v 2;e;c GotLengthGuard[v 1;v 3]]))
 |D Window,Root=>Some(equation(v 1)(c Resize[v 3;e;c GotLengthWindow[v 0;v 2;v 4]]))
 |R Sized,GotLengthGuard=>Some(equation(v 2)(c Blank[c JoinGuard[v 0;v 1;v 3]]))
 |R Sized,GotLengthWindow=>Some(equation(v 3)(c Blank[c JoinWindow[v 2;v 0;v 1;v 4]]))
 |R Blanked,JoinGuard=>Some(equation(d RawEnd[])(c Resize[v 0;v 1;c(Ordinal false)[v 2;v 3;v 4]]))
 |R Blanked,JoinWindow=>Some(equation(v 2)(c Resize[v 0;v 1;c(Ordinal true)[v 3;v 4;v 5]]))
 |R Sized,Ordinal tag=>Some(equation(r Converted[v 0;v 2;bit tag(v 1);v 3])(v 4))
 |R Counted,CountReturn=>Some(equation(v 0)(c Measure[c Starting[v 1;v 2;v 3;v 4;v 5]]))
 |R Measured,Starting=>Some(equation(v 2)(c Scan[v 0;v 3;v 4;c StartP[v 1;v 5;v 6]]))
 |D Nil,Scan=>Some(equation(v 0)(c DropIndex[c Last[v 1;v 2;v 3]]))
 |R Word,Last=>Some(equation(r Rows[v 1;v 2;v 0;e])(v 3))
 |D Cell,Scan=>Some(equation(v 3)(c(CopyInc true)[c NextWord[v 0;v 1;v 2;v 4;v 5;v 6]]))
 |R Index,NextWord=>Some(equation(v 3)(c Root[v 6;v 7;c GrabLeft[v 0;v 1;v 2;v 4;v 5;v 8]]))
 |R Converted,GrabLeft=>Some(equation(v 7)(c Root[v 0;v 1;c GrabRight[d QLeaf[v 2;bit false(v 4)];v 3;v 5;v 6;v 8;v 9]]))
 |R Converted,GrabRight=>Some(equation(v 8)(c Scan[v 7;v 0;v 1;c Rejoin[v 4;d QLeaf[v 2;bit true(v 6)];branch(lane(v 5))(lane(v 3));v 9]]))
 |R Rows,Rejoin=>Some(equation(r Rows[v 0;v 1;branch(v 4)(branch(v 5)(v 2));branch(v 6)(v 3)])(v 7))
 |_,_=>None end.
Definition pack_table(p:symbol)(n:phase):option(graph symbol nat):= match p,n with
 |D End,Take _=>Some(equation(r(Packet false)[v 0;e])(v 1))
 |D Branch,Take k=>Some(equation(v 2)(c(Height k)[v 0;v 1;v 3]))
 |D End,Height _=>Some(equation(r(Packet true)[e;v 1;v 0])(v 2))
 |D(Bit true),Height k=>Some(equation(branch(v 1)(v 2))(c(Take k)[v 0;c(Left k)[v 3]]))
 |R(Packet false),Left k=>Some(equation(v 1)(c(Take k)[v 0;c(Right k false)[v 2]]))
 |R(Packet true),Left k=>Some(equation(v 1)(c(Take k)[v 0;c(Right k true)[v 2;v 3]]))
 |R(Packet false),Right _ false=>Some(equation(r(Packet false)[bit true(v 0);v 1])(v 2))
 |R(Packet false),Right _ true=>Some(equation(r(Packet true)[bit true(v 0);v 1;v 2])(v 3))
 |R(Packet true),Right _ false=>Some(equation(r(Packet true)[bit true(v 0);v 1;v 2])(v 3))
 |R(Packet true),Right k true=>Some(equation(r(Packet true)[bit true(v 0);v 1;joiner k(v 3)(v 2)])(v 4))
 |_,_=>None end.
Definition finish_table(p:symbol)(n:phase):option(graph symbol nat):= match p,n with
 |R Rows,StartP=>Some(equation(v 3)(c(Take Length)[v 4;c Lengths[v 0;v 1;v 2;v 5;v 6]]))
 |R(Packet true),Lengths=>Some(equation(v 1)(c NoLengths[v 0;v 2;v 3;v 4;v 5;v 6;v 7]))
 |D End,NoLengths=>Some(equation(v 4)(c(Take Query)[bit true(v 0);c Queries[v 1;v 2;v 3;v 5;v 6]]))
 |R(Packet true),Queries=>Some(equation(v 1)(c NoQueries[v 0;v 2;v 3;v 4;v 5;v 6;v 7]))
 |D End,NoQueries=>Some(equation(v 4)(c DatumPlan[c HaveDatum[v 3;v 0;v 1;v 2;v 5;v 6]]))
 |D GaugeEnd,DatumPlan=>Some(equation(r DataPlan[ge;d Cend[]])(v 0))
 |D GaugeBit,DatumPlan=>Some(equation(v 0)(c DatumPlan[c DatumPop[v 1]]))
 |R DataPlan,DatumPop=>Some(equation(r DataPlan[gb(v 0);dc(v 1)])(v 2))
 |R DataPlan,HaveDatum=>Some(equation(v 2)(c AddrPlan[v 1;c HavePlan[v 0;v 3;v 4;v 5;v 6;v 7]]))
 |D GaugeEnd,AddrPlan=>Some(equation(r FinalPlan[ge;bit false(bit false e);ac(ac(v 0))])(v 1))
 |D GaugeBit,AddrPlan=>Some(equation(v 0)(c AddrPlan[v 1;c AddrPop[v 2]]))
 |R FinalPlan,AddrPop=>Some(equation(r FinalPlan[gb(v 0);bit false(bit false(v 1));ac(ac(v 2))])(v 3))
 |R FinalPlan,HavePlan=>Some(equation(v 4)(c HomePlan[c FinishHome[v 0;v 3;v 1;v 2;v 5;v 6;v 7;v 8]]))
 |D End,HomePlan=>Some(equation(r Word[e])(v 0))
 |D(Bit true),HomePlan=>Some(equation(v 0)(c HomePlan[c HomeState[v 1]]))
 |R Word,HomeState=>Some(equation(r Word[bit false(v 0)])(v 1))
 |R Word,FinishHome=>Some(equation(r Packed[v 1;v 2;d Check[v 5;d Finish[v 3;v 4;v 0;v 6;v 7]]])(v 8))
 |_,_=>None end.
Definition choose {A:Type}(x y:option A):=match x with Some z=>Some z|None=>y end.
Definition table(p n:symbol):=match n with C op=>choose(small p op)(choose(rows_table p op)(choose(pack_table p op)(finish_table p op)))|_=>None end.
Definition checked p op(g:graph symbol nat):=pos p &&negb(pos(C op))&&conserved(free_names g)(seq 0(aux p+aux(C op)))&&bound_ok g&&graph_arity aux g&&(size g<=?12).
Definition good (tab:symbol->phase->option(graph symbol nat)):=forall p op,match tab p op with Some g=>checked p op g|None=>true end=true.
Ltac cases:=repeat match goal with b:bool|-_=>destruct b|k:kind|-_=>destruct k end.
Ltac local_table:=intros [p|p|p] n;try reflexivity;destruct p;try reflexivity;destruct n;cases;reflexivity.
Lemma good_small:good small. Proof. local_table. Qed.
Lemma good_rows:good rows_table. Proof. local_table. Qed.
Lemma good_pack:good pack_table. Proof. local_table. Qed.
Lemma good_finish:good finish_table. Proof. local_table. Qed.
Lemma merge t u:good t->good u->good(fun p n=>choose(t p n)(u p n)).
Proof. intros T U p n;specialize(T p n);specialize(U p n);destruct(t p n);assumption. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p [n|n|n] g E;try discriminate;pose proof(merge good_small(merge good_rows(merge good_pack good_finish))p n)as W;
 cbn beta in W;unfold table in E;rewrite E in W;unfold checked in W;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in W;destruct W as [[[[[P N] F] B] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Print Assumptions signature.
Inductive endpoint:Set:=guard(length:nat)|window(ordinal length:nat).
Definition pairing:=(endpoint*endpoint)%type.
Fixpoint raw {A:Set} bs:term symbol A:=match bs with []=>d RawEnd[]|b::tl=>d(RawBit b)[raw tl]end.
Fixpoint word {A:Set}bs:term symbol A:=match bs with []=>e|b::tl=>bit b(word tl)end.
Fixpoint field {A:Set} n:term symbol A:=match n with 0=>ge|S k=>gb(field k)end.
Definition root {A:Set} w(x:endpoint):term symbol A:=match x with guard l=>d Guard[raw(digits w l)]|window j l=>d Window[raw(digits w j);raw(digits w l)]end.
Fixpoint roots {A:Set} w(xs:list pairing):term symbol A:=match xs with []=>d Nil[]|(l,r0)::tl=>d Cell[root w l;root w r0;roots w tl]end.
Definition entry {A:Set} raww coord rw xs(out next:term symbol A):=equation(roots raww xs)(c Count[c CountReturn[field coord;field rw;out;next]]).
