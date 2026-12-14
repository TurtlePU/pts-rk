From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetBits RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixMasterPorts.
From PTSrk.ExplicitPTS.research Require RadixMasterCompile RadixMasterRaw.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition input b bs:=place (@feed b)(RadixMasterRaw.input b bs).
Definition reject b:=place (@feed b)(RadixMasterRaw.reject b).
Definition result b ws:=RadixMasterCompile.legal (@feed b)(@Native b)ws.
Theorem raw b bs:exists g d v,RAMPortTrace.path (@pos b)(@table b)(input b bs)d v g /\
 ((exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=NetBits.width(S b)(length ws))ws /\@result b ws g) \/
 ((forall q,length bs<>Serial.bits(S b)q) /\g=reject b)) /\
 d<=RadixMasterCompile.charge b*(length bs+2) /\v<=RadixMasterCompile.charge b*(length bs+2)*Nat.log2_up(length bs+2).
Proof. apply(@RadixMasterCompile.raw (label b)b (@feed b)(@Native b)(@pos b)(@table b)(@pol b)(@inherited b)(fun _=>eq_refl)(@master b)(fun _=>eq_refl)). Qed.
Print Assumptions raw.
