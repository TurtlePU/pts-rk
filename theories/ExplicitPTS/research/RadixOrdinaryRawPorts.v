From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector PRAMNames Intervals ClosedTarget RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendIndexed RadixBackendRelocate RadixRAMBuild RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive style:Set:=Scalar|Operator|Boundary.
Inductive kind:Set:=Rank|Global|Index|Pi|Lam|App.
Definition tag k:=RadixBackendRelocate.tag_id(match k with Rank=>Framing.rSort 0|Global=>Framing.rGlobal 0|Index=>Framing.rVar 0|Pi=>Framing.rPi|Lam=>Framing.rLam|App=>Framing.rApp end).
Inductive ctl:Set:=Nil|Cons|RangesEnd|Range|WordEnd|WordBit(b:bool)|SpanEnd|SpanBit(b:bool)
 |Zip|Pull|Drop|Gone|First|Tag0|Tag1(b:bool)|Op0|Op1(b:bool)|Convert(s:style)|Val|Push(b:bool)
 |UseWord(k:kind)|UseEnd(k:kind)|Frame(k:kind)|Complete|Stop|Build|OpenRows.
Inductive label:Set:=Machine(s:RadixRAMBuild.label)|C(c:ctl).
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition k {U:Set} s(xs:list(term label U)):=node(Machine s)xs.
Definition bit {U:Set} b x:=@k U(RadixRAMBuild.hd(NetWords.Digit b))[x].
Definition end_ {U:Set}:=@k U(RadixRAMBuild.hd NetWords.E)[].
Definition pos a:=match a with Machine s=>RadixRAMBuild.pos s|C Nil|C Cons|C RangesEnd|C Range|C WordEnd|C(WordBit _)|C SpanEnd|C(SpanBit _)|C Gone|C Val|C Complete=>true|_=>false end.
Definition aux a:=match a with Machine s=>RadixRAMBuild.aux s|C Nil|C RangesEnd|C SpanEnd|C WordEnd|C Gone=>0|C Range|C Pull|C(Frame _)=>3
 |C Cons|C Zip|C Build|C OpenRows=>2|C First=>5|C Tag0|C(Tag1 _)|C Op0|C(Op1 _)|C(UseWord _)|C(UseEnd _)=>4|_=>1 end.
Definition v:=@var label nat.
Definition zip {U:Set} xs rs(o:term label U):=equation xs(c Zip[rs;o]).
Definition back {U:Set} x(o:term label U):=equation(c Val[x])o.
Definition out {U:Set} x(o:term label U):=equation(c Complete[x])o.
Definition fillbit m b:=match m with Operator=>false|_=>b end.
Definition pad {U:Set} m:term label U:=match m with Boundary=>end_|Scalar=>bit false(bit false end_)|Operator=>bit false(bit false(bit false(bit false end_)))end.
Definition use_scalar {U:Set} name payload e xs rs(o:term label U):=equation payload(c(Convert Scalar)[c(UseWord name)[e;xs;rs;o]]).
Definition tbl p n:=match p,n with
 |C Cons,C Zip=>Some(equation(v 2)(c Pull[v 0;v 1;v 3]))
 |C Range,C Pull=>Some(equation(v 0)(c Drop[c First[v 3;v 1;v 4;v 2;v 5]]))
 |C SpanEnd,C Drop=>Some(equation(c Gone[])(v 0))
 |C(SpanBit _),C Drop=>Some(equation(v 0)(c Drop[v 1]))
 |C Gone,C First=>Some(equation(v 0)(c Tag0[v 1;v 2;v 3;v 4]))
 |C(WordBit b),C Tag0=>Some(equation(v 0)(c(Tag1 b)[v 1;v 2;v 3;v 4]))
 |C(WordBit b),C(Tag1 a)=>Some(match a,b with false,false=>use_scalar Rank(v 0)(v 1)(v 2)(v 3)(v 4)|true,false=>use_scalar Global(v 0)(v 1)(v 2)(v 3)(v 4)
    |false,true=>use_scalar Index(v 0)(v 1)(v 2)(v 3)(v 4)|true,true=>equation(v 0)(c Op0[v 1;v 2;v 3;v 4])end)
 |C(WordBit b),C Op0=>Some(equation(v 0)(c(Op1 b)[v 1;v 2;v 3;v 4]))
 |C(WordBit b),C(Op1 a)=>Some(equation(v 0)(c(Convert Operator)[c(UseWord(if a then Lam else if b then App else Pi))[v 1;v 2;v 3;v 4]]))
 |C WordEnd,C(Convert Scalar)=>Some(back(pad Scalar)(v 0))
 |C WordEnd,C(Convert Operator)=>Some(back(pad Operator)(v 0))
 |C SpanEnd,C(Convert Boundary)=>Some(back(pad Boundary)(v 0))
 |C(WordBit b),C(Convert Scalar)=>Some(equation(v 0)(c(Convert Scalar)[c(Push b)[v 1]]))
 |C(WordBit _),C(Convert Operator)=>Some(equation(v 0)(c(Convert Operator)[c(Push false)[v 1]]))
 |C(SpanBit b),C(Convert Boundary)=>Some(equation(v 0)(c(Convert Boundary)[c(Push b)[v 1]]))
 |C Val,C(Push b)=>Some(back(bit b(v 0))(v 1))
 |C Val,C(UseWord k)=>Some(equation(v 1)(c(Convert Boundary)[c(UseEnd k)[v 0;v 2;v 3;v 4]]))
 |C Val,C(UseEnd k)=>Some(zip(v 2)(v 3)(c(Frame k)[v 1;v 0;v 4]))
 |C Complete,C(Frame k)=>Some(out(node(Machine(RadixRAMBuild.ind(RadixBackendIndexed.New(RadixBackendIndexed.Row(tag k)))))[v 1;v 2;v 0])(v 3))
 |C Nil,C Zip=>Some(equation(v 0)(c Stop[v 1]))
 |C RangesEnd,C Stop=>Some(out(node(Machine(RadixRAMBuild.ind(RadixBackendIndexed.New RadixBackendIndexed.Nil)))[])(v 0))
 |C Complete,C Build=>Some(equation(v 1)(c(Convert Boundary)[c OpenRows[v 0;v 2]]))
 |C Val,C OpenRows=>Some(equation(v 1)(node(Machine(RadixRAMBuild.New RadixRAMBuild.Loop))[v 0;node(Machine(RadixRAMBuild.tr RadixRAMTrie.Nil))[];v 2]))
 |_,_=>None end.
Definition table p n:=match p,n with Machine x,Machine y=>option_map(place Machine)(RadixRAMBuild.table x y)|_,_=>tbl p n end.
Lemma native p n:table(Machine p)(Machine n)=option_map(place Machine)(RadixRAMBuild.table p n). Proof. reflexivity. Qed.
Definition checked p n:=match tbl p n with None=>true|Some g=>pos p&&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end.
Lemma checked_local p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];try reflexivity;destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b|s:style|-_=>destruct s|k:kind|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n g E;destruct p as[p|p],n as[n|n].
 - rewrite native in E;destruct(RadixRAMBuild.table p n)as[z|]eqn:T;try discriminate;injection E as <-;eapply embedded;[exact(fun _=>eq_refl)|exact(fun _=>eq_refl)|apply RadixRAMBuild.signature|exact T].
 - discriminate.
 - destruct p;discriminate.
 - pose proof(checked_local(C p)(C n))as G;unfold checked in G;change(tbl(C p)(C n)=Some g)in E;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in G;destruct G as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok;lia. Qed.
Print Assumptions signature.
