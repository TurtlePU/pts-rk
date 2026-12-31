From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixScatterNextGeometry.
From PTSrk.ExplicitPTS.research Require RadixScatterNextSeams RadixScatterNextSeamPorts RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive cmd:Set:=Read(tag:bool)(s:state)|StepBit(tag:bool)(s:state)(m:bool)
 |Position(tag:bool)(s:state)(m w:bool)|BlockBit(tag:bool)(s:state)(m w p:bool)
 |IdBit(tag:bool)(s:state)(m w p b:bool)|Retain(tag:bool)(s:state)(digits:column)
 |End1|End2|End3|End4|Ready.
Inductive symbol:Set:=Sort(s:RadixPorts.symbol)|Cmd(c:cmd).
Definition positive s:=match s with Sort a=>RadixPorts.positive a|Cmd Ready=>true|_=>false end.
Definition arity s:=match s with Sort a=>RadixPorts.aux a|Cmd Ready=>14|Cmd(Retain _ _ _)|Cmd End4=>1
 |Cmd End1=>4|Cmd End2=>3|Cmd End3=>2|_=>5 end.
Definition v:=@var symbol nat.
Definition bus {A:Set} c(ws:list(term symbol A)):=node(Cmd c)ws.
Definition z {A:Set}:term symbol A:=node(Sort RadixPorts.EndKey)[].
Definition bit {A:Set} b(t:term symbol A):=node(Sort(RadixPorts.Digit b))[t].
Definition colnum r:=match r with Mask=>0|Step=>1|Id=>2|Group=>3|ParentLow=>4|ParentHigh=>5|Id0=>6|Id1=>7|Block0=>8|Block1=>9|Pos0=>10|End0=>11|Pos1=>12|RadixScatterNextGeometry.End1=>13 end.
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Sort a,Sort b=>option_map(place Sort)(RadixPorts.table a b)
 |Sort(RadixPorts.Digit m),Cmd(Read k s)=>Some(equation(v 1)(bus(StepBit k s m)[v 0;v 2;v 3;v 4;v 5]))
 |Sort(RadixPorts.Digit w),Cmd(StepBit k s m)=>Some(equation(v 2)(bus(Position k s m w)[v 1;v 0;v 3;v 4;v 5]))
 |Sort(RadixPorts.Digit p0),Cmd(Position k s m w)=>Some(equation(v 3)(bus(BlockBit k s m w p0)[v 1;v 2;v 0;v 4;v 5]))
 |Sort(RadixPorts.Digit b),Cmd(BlockBit k s m w p0)=>Some(equation(v 4)(bus(IdBit k s m w p0 b)[v 1;v 2;v 3;v 0;v 5]))
 |Sort(RadixPorts.Digit i),Cmd(IdBit k s m w p0 b)=>let x:=Column m w p0 b i in
  Some(equation(v 1)(bus(Read k(advance k s x))[v 2;v 3;v 4;v 0;bus(Retain k s x)[v 5]]))
 |Sort RadixPorts.EndKey,Cmd(Read _ _)=>Some(equation(v 0)(bus End1[v 1;v 2;v 3;v 4]))
 |Sort RadixPorts.EndKey,Cmd End1=>Some(equation(v 0)(bus End2[v 1;v 2;v 3]))
 |Sort RadixPorts.EndKey,Cmd End2=>Some(equation(v 0)(bus End3[v 1;v 2]))
 |Sort RadixPorts.EndKey,Cmd End3=>Some(equation(v 0)(bus End4[v 1]))
 |Sort RadixPorts.EndKey,Cmd End4=>Some(equation(bus Ready(repeat z 14))(v 0))
 |Cmd Ready,Cmd(Retain k s x)=>Some(equation(bus Ready(map(fun r=>bit(get k s x r)(v(colnum r)))regs))(v 14))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>positive p && negb(positive n) && conserved(free_names g)(seq 0(arity p+arity n)) && bound_ok g && graph_arity arity g && (size g<=?15)end.
Lemma all_rules p n:checked p n=true.
Proof. destruct p as[p|p],n as[n|n];destruct p,n;try reflexivity;
 repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed positive arity table 15.
Proof. intros p n rhs T;pose proof(all_rules p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Definition word {A:Set} bs:=rename Sort(@RadixPorts.bits A bs).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line positive table).
Definition start {A:Set} tag s ms ws ps bs ids(o:term symbol A):=equation(word ms)(bus(Read tag s)[word ws;word ps;word bs;word ids;o]).
Definition stop {A:Set} (fields:reg->bytes)(o:term symbol A):=equation(bus Ready(map(fun r=>word(fields r))regs))o.
Lemma scan {A:Set} ms:forall ws ps bs ids tag s(o:term symbol A),length ws=length ms->length ps=length ms->length bs=length ms->length ids=length ms->
 line(start tag s ms ws ps bs ids o)(6*length ms+5)(stop(output tag s(zipper ms ws ps bs ids))o).
Proof. induction ms as[|m ms IH];intros[|w ws][|p ps][|b bs][|i ids]tag s o W P B I;try discriminate.
 - do 5(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]);constructor.
 - cbn [length]in W,P,B,I;injection W as W;injection P as P;injection B as B;injection I as I.
   set(x:=Column m w p b i);cbn [length];replace(6*S(length ms)+5)with(S(S(S(S(S((6*length ms+5)+1))))))by lia.
   do 5(eapply RadixScatterNextLinearTrace.fire;[reflexivity|]).
   eapply RadixScatterNextLinearTrace.join;[apply (IH ws ps bs ids tag(advance tag s x)(bus(Retain tag s x)[o]));assumption|].
   apply RadixScatterNextLinearTrace.once;reflexivity.
Qed.
Theorem coordinates {A:Set} tag f k p b id(o:term symbol A):0<k<=f->p<2^f->b<2^f->id<2^f->(tag=true->b=p/2^k)->
 line(start tag initial(RadixScatterNextSeams.mask k f)(digits f(2^(k-1)))(digits f p)(digits f b)(digits f id)o)(6*f+5)
 (stop(expected tag f k p b id)o).
Proof. intros K P B I G;assert(L:length(RadixScatterNextSeams.mask k f)=f)by(apply RadixScatterNextSeamPorts.mask_width;lia).
 pose proof(@scan A(RadixScatterNextSeams.mask k f)(digits f(2^(k-1)))(digits f p)(digits f b)(digits f id)tag initial o
 ltac:(now rewrite L,digits_length)ltac:(now rewrite L,digits_length)ltac:(now rewrite L,digits_length)ltac:(now rewrite L,digits_length))as R.
 rewrite L in R;unfold stop in *;fold(dataset f k p b id)in R.
 replace(map(fun r=>@word A(expected tag f k p b id r))regs)with(map(fun r=>@word A(output tag initial(dataset f k p b id)r))regs)by(apply map_ext;intro r;now rewrite RadixScatterNextGeometry.coordinates by assumption);exact R. Qed.
Print Assumptions signature.
Print Assumptions coordinates.
