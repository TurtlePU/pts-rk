From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixCompactHostWords RadixCompactAccum RadixFileDemands RadixResolvePorts RadixResolveWords RadixPoolEmit.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition key s:=match s with RadixPoolEmit.Nil=>RadixResolvePorts.Nil|RadixPoolEmit.Guard b=>RadixResolvePorts.Guard b|RadixPoolEmit.Applied b=>RadixResolvePorts.Applied b end.
Definition output {U:Set} f xs:=@RadixCompactAccum.output RadixCompactHost.label RadixCompactHost.stage(fun b=>RadixCompactHost.row(RadixPoolEmit.Applied b))U RadixCompactHostWords.word f xs(node(RadixCompactHost.row RadixPoolEmit.Nil)[]).
Section Joined.
Variables(H:Set)(queue:RadixCompactHost.label->H)(selection:RadixResolvePorts.label->H).
Hypotheses(bits:forall b,queue(RadixCompactHost.native(RadixRAMTrie.hd b))=selection(RadixResolvePorts.mem b))
 (rows:forall r,queue(RadixCompactHost.row r)=selection(RadixResolvePorts.In(key r))).
Lemma word {U:Set} x:rename queue(@RadixCompactHostWords.word U x)=rename selection(RadixResolveWords.word RadixResolvePorts.Mem x).
Proof. induction x as[|b x IH];[change(@node H U(queue(RadixCompactHost.native(RadixRAMTrie.hd E)))[]=@node H U(selection(RadixResolvePorts.mem E))[]);now rewrite bits|
 change(node(queue(RadixCompactHost.native(RadixRAMTrie.hd(Digit b))))[rename queue(@RadixCompactHostWords.word U x)]=node(selection(RadixResolvePorts.mem(Digit b)))[rename selection(RadixResolveWords.word RadixResolvePorts.Mem x)]);now rewrite bits,IH]. Qed.
Theorem encoded {U:Set} f xs:rename queue(@output U f xs)=rename selection(RadixFileDemands.stream f xs).
Proof. induction xs as[|[b|i j k cl]tl IH].
 - change(@node H U(queue(RadixCompactHost.row RadixPoolEmit.Nil))[]=@node H U(selection(RadixResolvePorts.In(key RadixPoolEmit.Nil)))[]);now rewrite rows.
 - change(node(queue(RadixCompactHost.row(RadixPoolEmit.Guard b)))[rename queue(@output U f tl)]=node(selection(RadixResolvePorts.In(key(RadixPoolEmit.Guard b))))[rename selection(RadixFileDemands.stream f tl)]);now rewrite rows,IH.
 - unfold output in *;cbn [RadixCompactAccum.output RadixCompactAccum.emit RadixFileDemands.stream RadixResolvePorts.inp rename map];rewrite rows,!word,IH;reflexivity. Qed.
End Joined.
Print Assumptions encoded.
