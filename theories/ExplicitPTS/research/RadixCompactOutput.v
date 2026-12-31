From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixCompactBase RadixCompactStream.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Stream.
Variable b:nat.
Local Abbreviation L:=(RadixCompactBase.label b).
Local Abbreviation j:=(@RadixCompactBase.front b).
Local Abbreviation obs:=(fun x=>@RadixCompactBase.old b(@RadixCompactRelease.resolver b x)).
Lemma row x:j(RadixCompactHost.row x)=obs(RadixResolvePorts.In(RadixCompactCommon.request x)).
Proof. apply(@RadixCompactBase.shared b(RadixCompactCommon.Item x));reflexivity. Qed.
Lemma digit h:j(RadixCompactHost.native(RadixRAMTrie.hd h))=obs(RadixResolvePorts.mem h).
Proof. apply(@RadixCompactBase.shared b(RadixCompactCommon.Memory(RadixRAMTrie.hd h)));destruct h;reflexivity. Qed.
Theorem emitted {A:Set} f xs:rename j(@RadixCompactStream.output A f xs)=rename obs(RadixFileDemands.stream f xs).
Proof. apply(@RadixCompactStream.encoded L j obs digit row). Qed.
End Stream.
Print Assumptions emitted.
