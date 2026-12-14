From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixPortUnion RadixChoiceSource RadixResolvePorts RadixVerdictExecute.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition from_forest t:=RadixSerialCatalogPorts.inst(RadixAtlasPorts.inst t).
Definition from_raw d:=from_forest(RadixChoiceSource.forest d).
Definition forest_view a:=match RadixAtlasPorts.read a with Some f=>RadixChoiceSource.decode f|None=>None end.
Definition key d:=RadixResolvePorts.Old(RadixChoiceLookup.Old(RadixChoicePorts.Raw d)).
Definition trie t:=RadixResolvePorts.Old(RadixChoiceLookup.Old(RadixChoicePorts.Mem t)).
Definition out_tag d:=match d with RadixResolvePorts.PNil=>RadixVerdictWire.Nil|RadixResolvePorts.PairCell=>RadixVerdictWire.Cell
 |RadixResolvePorts.GuardRoot=>RadixVerdictWire.Guard|RadixResolvePorts.WindowRoot=>RadixVerdictWire.Window end.
Definition out_read t:=match t with RadixVerdictWire.Nil=>Some RadixResolvePorts.PNil|RadixVerdictWire.Cell=>Some RadixResolvePorts.PairCell
 |RadixVerdictWire.Guard=>Some RadixResolvePorts.GuardRoot|RadixVerdictWire.Window=>Some RadixResolvePorts.WindowRoot|_=>None end.
Definition front_read s:=match s with RadixSerialCatalogPorts.Front f=>match RadixSerialCatalogPorts.fout f with Some(RadixPositionPorts.Mem t)=>Some(trie t)|_=>None end
 |RadixSerialCatalogPorts.Back a=>option_map key(forest_view a)end.
Lemma front_key d:front_read(from_raw d)=Some(key d). Proof. destruct d;try destruct k;reflexivity. Qed.
Lemma front_inverse a d:forest_view a=Some d->from_raw d=RadixSerialCatalogPorts.Back a.
Proof. unfold forest_view,from_raw,from_forest;destruct(RadixAtlasPorts.read a)as[t|]eqn:R;try discriminate;intros D.
 rewrite(@RadixChoiceSource.exact_label t d D),(@RadixAtlasPorts.exact_label a t R).
 assert(B:RadixSerialCatalogPorts.bout a=None).
 { rewrite <-(@RadixAtlasPorts.exact_label a t R),<-(@RadixChoiceSource.exact_label t d D);destruct d;try destruct k;reflexivity. }
 unfold RadixSerialCatalogPorts.inst;now rewrite B. Qed.
Section Host.
Variable b:nat.
Definition forest s:=@RadixVerdictExecute.source b(@RadixMasterFeed.Front b(from_forest s)).
Definition provide s:option(RadixVerdictExecute.label b):=match s with
 |RadixResolvePorts.Old(RadixChoiceLookup.Old(RadixChoicePorts.Raw d))=>Some(forest(RadixChoiceSource.forest d))
 |RadixResolvePorts.Old(RadixChoiceLookup.Old(RadixChoicePorts.Mem t))=>Some(RadixVerdictExecute.memory b t)
 |RadixResolvePorts.Out d=>Some(RadixVerdictExecute.Private b(out_tag d))|_=>None end.
Definition identify (k:RadixVerdictExecute.label b):=match k with
 |@RadixVerdictExecute.Base _ (@RadixExecutePorts.Old _ (@RadixMasterPorts.Source _ (@RadixMasterFeed.Front _ f)))=>front_read f
 |RadixVerdictExecute.Private _ d=>option_map RadixResolvePorts.Out(out_read d)|_=>None end.
Lemma reflected p a:provide p=Some a->identify a=Some p.
Proof. destruct p as[[[d|t|c]|c]|d|d|c];try discriminate;cbn[provide];intros E;injection E as <-;[apply front_key|reflexivity|destruct d;reflexivity]. Qed.
Lemma actual a x:identify a=Some x->provide x=Some a.
Proof. destruct a as[e|d|r|c];try discriminate.
 - destruct e as[e|c| | |];try discriminate;destruct e as[h|n];try discriminate;destruct h as[h|h|h|h|h];try discriminate;cbn[identify].
   destruct h as[h|a];unfold front_read.
   + destruct(RadixSerialCatalogPorts.fout h)as[[o|t|c]|]eqn:F;try discriminate;intros H;injection H as <-;pose proof(@RadixSerialCatalogPorts.fin_exact h (RadixPositionPorts.Mem t) F)as Q;now rewrite <-Q.
   + destruct(forest_view a)as[d|]eqn:F;try discriminate;intros H;injection H as <-;cbn[provide key];unfold forest;fold (from_raw d);now rewrite(@front_inverse _ _ F).
 - destruct d;try discriminate;intros E;now injection E as <-.
Qed.
Definition label:=@RadixPortUnion.label(RadixVerdictExecute.label b)RadixResolvePorts.label.
Definition main:=@RadixPortUnion.Left(RadixVerdictExecute.label b)RadixResolvePorts.label.
Definition resolve:=RadixPortUnion.install provide.
Definition pos:=RadixPortUnion.pos(@RadixVerdictExecute.pos b)RadixResolvePorts.pos.
Definition aux:=RadixPortUnion.aux(@RadixVerdictExecute.aux b)RadixResolvePorts.aux.
Definition table:=RadixPortUnion.table provide identify(@RadixVerdictExecute.table b)RadixResolvePorts.table.
Lemma pol p a:provide p=Some a->RadixVerdictExecute.pos a=RadixResolvePorts.pos p.
Proof. destruct p as[[[d|t|c]|c]|d|d|c];try discriminate;cbn[provide];intros E;injection E as <-;[destruct d;try destruct k;reflexivity|reflexivity|destruct d;reflexivity]. Qed.
Lemma ar p a:provide p=Some a->RadixVerdictExecute.aux a=RadixResolvePorts.aux p.
Proof. destruct p as[[[d|t|c]|c]|d|d|c];try discriminate;cbn[provide];intros E;injection E as <-;[destruct d;try destruct k;reflexivity|reflexivity|destruct d;reflexivity]. Qed.
Lemma compatible p n x y g:provide p=Some x->provide n=Some y->RadixResolvePorts.table p n=Some g->
 option_map(place main)(RadixVerdictExecute.table x y)=Some(place resolve g).
Proof. destruct p as[[[d|t|c]|c]|p|p|p],n as[[[a|u|s]|s]|n|n|n];try discriminate;cbn[provide];intros P N;injection P as <-;injection N as <-;
 lazymatch goal with |- _ -> ?rhs=>change(option_map(place RadixResolvePorts.Old)(option_map(place RadixChoiceLookup.Old)(option_map(place RadixChoicePorts.Mem)(RadixRAMTrie.table t u)))=Some g -> rhs)end.
 destruct(RadixRAMTrie.table t u)as[z|]eqn:E;try discriminate;intros G;injection G as <-;rewrite(RadixVerdictExecute.memory_hit _ _ _ E);cbn[option_map];rewrite !place_twice;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. apply(@RadixPortUnion.signature _ _ provide identify actual _ _ _ _ _ _ pol ar 12(24+S b));[apply RadixVerdictExecute.signature|apply RadixResolvePorts.signature|lia]. Qed.
Lemma inherited p n g:RadixResolvePorts.table p n=Some g->table(resolve p)(resolve n)=Some(place resolve g).
Proof. apply(@RadixPortUnion.installed_hit _ _ provide identify reflected _ _ compatible). Qed.
Lemma native p n:table(main(RadixVerdictExecute.native b p))(main(RadixVerdictExecute.native b n))=option_map(place(fun s=>main(RadixVerdictExecute.native b s)))(RadixLevelHost.table p n).
Proof. lazymatch goal with |- _ = ?rhs=>change(option_map(place main)(RadixVerdictExecute.table(RadixVerdictExecute.native b p)(RadixVerdictExecute.native b n))=rhs)end;rewrite RadixVerdictExecute.native_table;destruct(RadixLevelHost.table p n);[cbn;rewrite place_twice|];reflexivity. Qed.
End Host.
Print Assumptions signature.
