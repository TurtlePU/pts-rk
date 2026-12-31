From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixMasterFeed RadixScatterNextMaster RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition slot s:=match s with
 |RadixMasterFeed.Data a=>RadixScatterNextMaster.sort a
 |RadixMasterFeed.Distribute=>RadixScatterNextMaster.Old(RadixScatterNextDistribute.Ctl RadixScatterNextDistribute.Begin)
 |RadixMasterFeed.Compile=>RadixScatterNextMaster.Ctl RadixScatterNextMaster.Begin end.
Lemma slot_pol s:RadixScatterNextMaster.positive(slot s)=RadixMasterFeed.dest_pos s.
Proof. destruct s as[s| |];try destruct s;reflexivity. Qed.
Lemma slot_aux s:RadixScatterNextMaster.arity(slot s)=RadixMasterFeed.dest_aux s.
Proof. destruct s as[s| |];try destruct s;reflexivity. Qed.
Section Host.
Variable b:nat.
Inductive label:Set:=Source(s:RadixMasterFeed.label b)|Native(s:RadixScatterNextMaster.symbol).
Definition feed x:=match x with RadixMasterFeed.Native _ t=>Native(slot t)|_=>Source x end.
Definition pos k:=match k with Source s=>RadixMasterFeed.pos s|Native s=>RadixScatterNextMaster.positive s end.
Definition aux k:=match k with Source s=>RadixMasterFeed.aux s|Native s=>RadixScatterNextMaster.arity s end.
Definition table p n:=match p,n with Source x,Source y=>option_map(place feed)(RadixMasterFeed.table x y)
 |Native x,Native y=>option_map(place Native)(RadixScatterNextMaster.table x y)|_,_=>None end.
Lemma pol x:pos(feed x)=RadixMasterFeed.pos x. Proof. destruct x;try reflexivity;apply slot_pol. Qed.
Lemma ar x:aux(feed x)=RadixMasterFeed.aux x. Proof. destruct x;try reflexivity;apply slot_aux. Qed.
Lemma inherited p n h:RadixMasterFeed.table p n=Some h->table(feed p)(feed n)=Some(place feed h).
Proof. destruct p,n;try discriminate;intro E;unfold feed,table;now rewrite E. Qed.
Lemma master p n:table(Native p)(Native n)=option_map(place Native)(RadixScatterNextMaster.table p n). Proof. reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. intros[p|p][n|n]h E;try discriminate.
 - unfold table in E;destruct(RadixMasterFeed.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   pose proof(@embedded _ _ feed (@RadixMasterFeed.pos b) pos (@RadixMasterFeed.aux b) aux (@RadixMasterFeed.table b)(24+S b)p n z pol ar (@RadixMasterFeed.signature b) R)as[L[N[K1[K2[K3 Z]]]]];
   rewrite pol in L,N;rewrite !ar in K1;repeat split;assumption.
 - rewrite master in E;destruct(RadixScatterNextMaster.table p n)as[z|]eqn:R;try discriminate;injection E as <-;
   destruct(@embedded _ _ Native RadixScatterNextMaster.positive pos RadixScatterNextMaster.arity aux RadixScatterNextMaster.table 24 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixScatterNextMaster.signature R)as[L[N[K1[K2[K3 Z]]]]];repeat split;try assumption;lia. Qed.
End Host.
Print Assumptions signature.
