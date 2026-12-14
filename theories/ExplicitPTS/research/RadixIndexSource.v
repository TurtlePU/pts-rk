From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixGroundPorts RadixChoiceSource RadixMasterSocket.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition from_forest b s:=@RadixMasterFeed.Front b(RadixSerialCatalogPorts.inst(RadixAtlasPorts.inst s)).
Section Layer.
Variable b:nat.
Local Abbreviation holdtype:=(term RadixAtlasPorts.label (term RadixPoolHost.label unit)).
Lemma no_child {S A:Set}(xs:list(term S A))t:flat_map names xs=[]->In t xs->names t=[].
Proof. induction xs as[|a xs IH];cbn[flat_map In];[tauto|intros E [<-|I];apply app_eq_nil in E as[L R];auto]. Qed.
Lemma forest hold(t:term RadixForestPorts.label unit):names t=[]->RadixMasterSocket.forest b hold t=rename(from_forest b)t.
Proof. induction t using terms;[discriminate|];intro N;unfold RadixMasterSocket.forest,RadixMasterSocket.draw;cbn[rename sub_term];rewrite !map_map;f_equal;apply map_ext_in;intros t T;
 apply(proj1(Forall_forall _ _)H t T);eapply no_child;[exact N|exact T]. Qed.
Context {U:Set}(j:RadixMasterFeed.label b->U)(i:RadixChoicePorts.label->U)
 (match_data:forall d,j(from_forest b(RadixChoiceSource.forest d))=i(RadixChoicePorts.Raw d)).
Theorem directory (hold:holdtype) f rs pin entries:
 rename j(RadixMasterSocket.forest b hold(RadixForestCatalog.dirs f rs pin entries(RadixForestPorts.c RadixForestPorts.Empty[])))=
 rename i(@RadixChoiceBuild.owners unit f(RadixChoiceSource.records f rs pin entries)).
Proof. rewrite forest,rename_twice by apply RadixGroundPorts.dirs;now apply RadixChoiceSource.directory. Qed.
Lemma field(hold:holdtype)f n:rename j(RadixMasterSocket.forest b hold(RadixForestRun.field f n))=rename i(@RadixChoiceWords.field unit f n).
Proof. rewrite forest,rename_twice;[now apply RadixChoiceSource.field|].
 pose proof(@RadixChoiceSource.field RadixForestPorts.label unit (fun x=>x) RadixGroundPorts.to_forest (fun d=>eq_refl)f n)as E;
 apply(f_equal (@names _ _))in E;rewrite !free_port in E;rewrite E;apply RadixGroundPorts.rawword.
Qed.
End Layer.
Print Assumptions directory.
