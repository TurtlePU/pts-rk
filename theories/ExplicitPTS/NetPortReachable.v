From Stdlib Require Import Arith.PeanoNat List Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetPortDiscipline PRAMPortSerial PRAMFiniteVerifier PRAMFiniteBoundary RAMPortGraph RAMPortTrace RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Section Verifier.
Variables(a:NetChosenLayout.coefficients)(mode:bool)(c:nat).
Local Abbreviation run:=(RAMPortTrace.path(PRAMFiniteVerifier.positive a mode c)(PRAMFiniteVerifier.table a mode c)).
Definition connected(g:graph(PRAMFiniteVerifier.symbol a mode c) Datatypes.unit):=free_names g=[tt] /\legal(PRAMFiniteVerifier.arity a mode c)g.
Theorem invariant start d w t:PRAMFiniteBoundary.one_out a mode c start->run start d w t->connected t.
Proof. intros [W [B [Ar Ex]]] R;destruct(NetPortDiscipline.reachable _ _ _ _ (PRAMFiniteVerifier.signature a mode c) _ _ _ _ R (conj B Ar))as [P L];split;[apply Permutation_length_1_inv;apply Permutation_sym;eapply Permutation_trans;[exact P|apply Permutation_refl' ;exact W]|exact L]. Qed.
Theorem stream bs d w t:run(place(PRAMFiniteVerifier.code a mode c)(PRAMPortSerial.serial_bits c bs))d w t->connected t.
Proof. apply invariant,PRAMFiniteBoundary.bits. Qed.
Theorem words ws d w t:run(place(PRAMFiniteVerifier.code a mode c)(PRAMPortSerial.serial_words ws))d w t->connected t.
Proof. apply invariant,PRAMFiniteBoundary.words. Qed.
Theorem bank x d w t:wires x=[]->run(place(PRAMFiniteVerifier.code a mode c)(PRAMPortSerial.bank x))d w t->connected t.
Proof. intros C;apply invariant,PRAMFiniteBoundary.bank,C. Qed.
End Verifier.
