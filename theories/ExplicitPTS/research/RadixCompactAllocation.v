From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetFrontRates PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetPortDiscipline CompactRecords.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeNames RadixRAMTreeRecode RadixRAMTreeWidth RadixPositiveSpace RadixStoreErase.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Allocation.
Lemma data_shape {S A:Set}(hd:NetWords.head->S)(aux:S->nat)(deg:forall h,aux(hd h)=NetWords.arity h)t:
 term_arity aux(@datum S hd A(fun _=>node(hd E)[])t)=true.
Proof. induction t;cbn [datum term_arity length forallb];rewrite !deg,?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma data_mass {S A:Set}(hd:NetWords.head->S)t:agents(@datum S hd A(fun _=>node(hd E)[])t)<=3*NetWords.agents t+1.
Proof. induction t;cbn[datum agents map fold_right NetWords.agents];lia. Qed.
Lemma syntax_shape {A:Set} x:term_arity RadixBackendSyntax.aux(@RadixOperandForest.drawing A x)=true.
Proof. assert(V:forall bs,term_arity RadixBackendSyntax.aux(@RadixBackendSyntax.word A bs)=true).
 { intro bs;unfold RadixBackendSyntax.word,RadixBackendSyntax.source;apply data_shape;intro h;destruct h;reflexivity. }
 induction x;cbn[RadixOperandForest.drawing RadixBackendSyntax.make term_arity length forallb];rewrite V,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Lemma syntax_owned {A:Set} x:RadixPositiveErase.owned RadixBackendSyntax.pos RadixBackendSyntax.aux 10(@RadixOperandForest.drawing A x)=true.
Proof. assert(W:forall bs,RadixPositiveErase.owned RadixBackendSyntax.pos RadixBackendSyntax.aux 10(@RadixBackendSyntax.word A bs)=true).
 { induction bs;[reflexivity|change(true && RadixPositiveErase.owned RadixBackendSyntax.pos RadixBackendSyntax.aux 10(@RadixBackendSyntax.word A bs) && true=true);now rewrite IHbs]. }
 induction x;cbn[RadixOperandForest.drawing RadixBackendSyntax.make RadixPositiveErase.owned forallb length];rewrite W,?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Definition start a t:=RadixRAMTreeWidth.initial false(@RadixOperandForest.drawing unit a)(rename RadixRAMTreeWidth.prep(RadixRAMTreeNames.marks 0))(rename RadixRAMTreeWidth.prep(RadixRAMTreeNames.input_bank t))(var tt).
Lemma initial_shape a t:legal RadixRAMTreeWidth.aux(start a t).
Proof. split;[exact I|]. unfold start,RadixRAMTreeWidth.initial,RadixRAMTreeNames.input_bank;cbn[graph_arity term_arity forallb length].
 rewrite (@connections _ _ RadixRAMTreeWidth.from_syntax RadixBackendSyntax.aux RadixRAMTreeWidth.aux(fun _=>eq_refl)),syntax_shape,!rename_twice.
 rewrite(@connections _ _ (fun x=>RadixRAMTreeWidth.prep(RadixRAMTreeNames.body x))RadixBackendRelocate.aux RadixRAMTreeWidth.aux(fun _=>eq_refl)).
 unfold RadixBackendRelocate.source;rewrite(@data_shape _ unit RadixBackendRelocate.hd RadixBackendRelocate.aux(fun h=>ltac:(destruct h;reflexivity)));reflexivity. Qed.
Lemma initial_mass w ws a t:let q:=length ws in let h:=Nat.log2_up q in
 RadixBackendSyntax.width_ok w(@RadixOperandForest.drawing unit a)->RadixOrdinaryForest.count a<=q->
 Forall(fun x:list bool=>length x=w)ws->NetWords.regular h t->NetWords.words t=map NetBits.stream ws++repeat NetWords.Blank(2^h-q)->
 size(start a t)<=50*(q+1)*(w+2).
Proof. intros q h Fit N W Reg Cells;pose proof(@RadixRAMTreeRecode.skeleton h t Reg)as M;rewrite Cells,RadixRAMTreeRecode.heap_app,(@RadixRAMTreeRecode.heap_words w ws W),RadixRAMTreeRecode.heap_blanks in M.
 pose proof(padded_capacity q)as Cap;fold h in Cap;fold q in M;pose proof(@data_mass _ unit RadixBackendRelocate.hd t)as Bound.
 pose proof(@RadixBackendSyntax.storage_exact unit _ _ (@RadixOperandForest.layout unit a)w Fit)as Storage.
 change(agents(@RadixOperandForest.drawing unit a)=(w+2)*RadixOrdinaryForest.count a)in Storage.
 unfold start,RadixRAMTreeWidth.initial,RadixRAMTreeNames.input_bank;cbn [size agents fold_right map];rewrite !count_ports,Storage.
 change(agents(@RadixBackendRelocate.source unit t)<=3*NetWords.agents t+1)in Bound.
 change(agents(RadixRAMTreeNames.marks 0))with 1;change(agents(@RadixRAMTreeWidth.c unit RadixOperandWidth.Begin[var tt]))with 1;nia. Qed.
Lemma output_charge q w s d:
 s<=50*(q+1)*(w+2)->d<=1600*(q+1)*(5+w)->s+12*d<=20000*(q+1)*(5+w).
Proof.
 intros Start Work;rewrite <-!Nat.mul_assoc in Start,Work|-*.
 assert(B:s<=50*((q+1)*(5+w))).
 { eapply Nat.le_trans;[exact Start|];apply Nat.mul_le_mono_l,Nat.mul_le_mono_l;lia. }
 set(u:=(q+1)*(5+w))in *;eapply Nat.le_trans with(m:=50*u+12*(1600*u)).
 - apply Nat.add_le_mono;[exact B|apply Nat.mul_le_mono_l,Work].
 - rewrite Nat.mul_assoc,<-Nat.mul_add_distr_r;apply Nat.mul_le_mono_r,Nat.leb_le;vm_compute;reflexivity.
Qed.
End Allocation.
