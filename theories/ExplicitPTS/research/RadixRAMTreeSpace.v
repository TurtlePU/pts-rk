From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector NetFrontRates PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft NetPortDiscipline.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeHost RadixRAMTreeSerial RadixFront RadixPositiveSpace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Fixpoint word(bs:list bool):term RadixRAMTreeHost.label unit:=match bs with []=>node(RadixRAMTreeHost.read(RadixRAMTreeSerial.dat NetWords.E))[]|b::tl=>node(RadixRAMTreeHost.read(RadixRAMTreeSerial.dat(NetWords.Digit b)))[word tl]end.
Definition input c bs:=place RadixRAMTreeHost.read(RadixRAMTreeSerial.input c bs).
Lemma word_shape b:term_arity RadixRAMTreeHost.aux(word b)=true /\ agents(word b)=S(length b).
Proof. induction b as[|v b [Form Count]];[split;reflexivity|cbn[word term_arity length agents map fold_right forallb];change(RadixRAMTreeHost.aux(RadixRAMTreeHost.read(RadixRAMTreeSerial.dat(NetWords.Digit v))))with 1;rewrite Form,Count;cbn;lia || auto]. Qed.
Lemma stream_ bs:rename RadixRAMTreeHost.read(@datum RadixRAMTreeSerial.host RadixRAMTreeSerial.dat unit(fun _=>var tt)(NetBits.stream bs))=word bs.
Proof. induction bs;[reflexivity|cbn[word NetBits.stream datum rename map];cbn[word]in IHbs;now rewrite IHbs]. Qed.
Lemma marks_ n:rename RadixRAMTreeHost.read(@datum RadixRAMTreeSerial.host RadixRAMTreeSerial.dat unit(fun _=>var tt)(NetBits.unary n))=word(repeat false n).
Proof. induction n;[reflexivity|change(node(RadixRAMTreeHost.read(RadixRAMTreeSerial.dat(NetWords.Digit false)))[rename RadixRAMTreeHost.read(datum RadixRAMTreeSerial.dat(fun _=>var tt)(NetBits.unary n))]=node(RadixRAMTreeHost.read(RadixRAMTreeSerial.dat(NetWords.Digit false)))[word(repeat false n)]);now rewrite IHn]. Qed.
Lemma beginning c bs:input c bs=equation(word bs)(node(RadixRAMTreeHost.read(RadixRAMTreeSerial.Reader NetBits.Boundary))[word [];word [];word [];word(repeat false c);node(RadixRAMTreeHost.read RadixRAMTreeSerial.Start)[var tt]]).
Proof. lazymatch goal with |- _ = ?rhs => change(equation(rename RadixRAMTreeHost.read(datum RadixRAMTreeSerial.dat(fun _=>var tt)(NetBits.stream bs)))(node(RadixRAMTreeHost.read(RadixRAMTreeSerial.Reader NetBits.Boundary))[word [];word [];word [];rename RadixRAMTreeHost.read(datum RadixRAMTreeSerial.dat(fun _=>var tt)(NetBits.unary(NetBits.width c 0)));node(RadixRAMTreeHost.read RadixRAMTreeSerial.Start)[var tt]])=rhs)end;
 replace(NetBits.width c 0)with c by(change(c=c*1);lia);now rewrite stream_,marks_. Qed.
Theorem sized c bs:legal RadixRAMTreeHost.aux(input c bs) /\size(input c bs)<=length bs+c+7.
Proof. rewrite beginning;destruct(word_shape bs)as[A Size],(word_shape(repeat false c))as[C Count];rewrite repeat_length in Count;
 split;[split;[exact I|cbn[graph_arity term_arity forallb length];rewrite !RadixRAMTreeHost.input_aux,A,C;reflexivity]|]. cbn[RAMPortGraph.size RAMPortGraph.agents fold_right map]. unfold RadixRAMTreeHost.label in Size,Count;rewrite Size,Count;cbn;lia. Qed.
Print Assumptions sized.
