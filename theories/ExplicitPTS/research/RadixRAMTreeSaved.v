From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeAssets RadixRAMTreeNames RadixOperandForest RadixBackendSyntax RadixBackendRelocate RadixOrdinarySteps RadixOrdinaryHost RadixOrdinaryFinalHost RadixOrdinaryRawHost RadixOrdinaryRawBackend RadixRAMTreeWidth RadixPositiveErase RadixStoreErase.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition bring s:=RadixOrdinaryRawHost.before(RadixOrdinaryFinalHost.Prep s).
Lemma bits {U:Set}v:RadixPositiveErase.owned RadixBackendSyntax.pos RadixBackendSyntax.aux 4(@RadixBackendSyntax.word U v)=true.
Proof. induction v;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;try reflexivity;assumption]. Qed.
Lemma ast {U:Set}x:RadixPositiveErase.owned RadixBackendSyntax.pos RadixBackendSyntax.aux 10(@RadixOperandForest.drawing U x)=true.
Proof. induction x;cbn [RadixOperandForest.drawing RadixBackendSyntax.make RadixPositiveErase.owned length forallb RadixBackendSyntax.pos RadixBackendSyntax.aux RadixBackendSyntax.width];rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;match goal with |-context[RadixPositiveErase.owned RadixBackendSyntax.pos RadixBackendSyntax.aux 10(RadixBackendSyntax.word ?v)]=>rewrite(@RadixStoreErase.weaken _ _ RadixBackendSyntax.pos RadixBackendSyntax.aux 4 10 _ ltac:(lia)(@bits U v))end;reflexivity. Qed.
Lemma syntax {U:Set}x:RadixPositiveErase.owned RadixOrdinaryRawHost.pos RadixOrdinaryRawHost.aux 10(rename bring(@RadixOrdinarySteps.src U x))=true.
Proof. unfold RadixOrdinarySteps.src;rewrite rename_twice;eapply (@RadixStoreErase.lift _ _ _ (fun s=>bring(RadixOrdinarySteps.syntax s)) RadixBackendSyntax.pos RadixOrdinaryRawHost.pos RadixBackendSyntax.aux RadixOrdinaryRawHost.aux 10 _ (fun _=>eq_refl)(fun _=>eq_refl));apply ast. Qed.
Lemma ticks {U:Set}n:RadixPositiveErase.owned RadixBackendRelocate.pos RadixBackendRelocate.aux 4(@RadixBackendRelocate.marks U n)=true.
Proof. induction n;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;try reflexivity;assumption]. Qed.
Lemma marks n:RadixPositiveErase.owned RadixOrdinaryRawHost.pos RadixOrdinaryRawHost.aux 10(rename bring(RadixRAMTreeNames.marks n))=true.
Proof. unfold RadixRAMTreeNames.marks;rewrite rename_twice;apply RadixStoreErase.weaken with(lim:=4);[lia|];eapply (@RadixStoreErase.lift _ _ _ (fun s=>bring(RadixRAMTreeNames.body s)) RadixBackendRelocate.pos RadixOrdinaryRawHost.pos RadixBackendRelocate.aux RadixOrdinaryRawHost.aux 4 _ (fun _=>eq_refl)(fun _=>eq_refl));apply ticks. Qed.
Lemma count {U:Set}w n:RadixPositiveErase.owned RadixOrdinaryRawHost.pos RadixOrdinaryRawHost.aux 10(@RadixOrdinaryRawBackend.left U(RadixOrdinaryBackend.num w n))=true. Proof. apply RadixRAMTreeAssets.left_own,RadixRAMTreeAssets.base_num. Qed.
Print Assumptions syntax.
Print Assumptions marks.
