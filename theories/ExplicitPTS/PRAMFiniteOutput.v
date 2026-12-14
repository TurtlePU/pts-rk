From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetChosenLayout NetNativeRules NetPortVerifier
 PRAMPortData PRAMPortAlphabet PRAMFiniteAlphabet PRAMFiniteSymbol PRAMCompileAlphabet PRAMFiniteVerifier
 PRAMPortSerial PRAMPortBook PRAMPortSymbolCode RAMPortGraph RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Section Decode.
Variable a:NetChosenLayout.coefficients.
Variable m:bool.
Variable c:nat.
Definition view (l:PRAMFiniteVerifier.symbol a m c):option NetWords.head:=
 match snd l with Some i=>NetPortVerifier.head_at(element(codes a m c)i)|None=>None end.
Lemma data_named h:In(NetPortVerifier.data h)(codes a m c).
Proof.
 unfold codes,PRAMPortBook.alphabet,PRAMFiniteAlphabet.alphabet;apply in_or_app;left;apply in_or_app;right;
 exact(PRAMPortAlphabet.data_named (parameters a m c)(source a m c)(NetPortVerifier.data h) h eq_refl).
Qed.
Lemma known h:view(code a m c(NetPortVerifier.data h))=Some h.
Proof.
 destruct(listed symbol_dec _ _ (data_named h))as [i L];unfold view,code,encode;cbn [snd];
 rewrite L,(selected symbol_dec _ _ i L);reflexivity.
Qed.
(** External readback at the one output wire. Every bit is distinguished
    in the finite alphabet, including both representations of zero. *)
Fixpoint read_word {A:Set}(t:term (PRAMFiniteVerifier.symbol a m c) A):option(list bool):=
 match t with node k []=>match view k with Some E=>Some []|_=>None end
 |node k [r]=>match view k with Some(Digit b)=>option_map(cons b)(read_word r)|_=>None end
 |_=>None end.
Definition word out:=rename(code a m c)(PRAMPortSerial.input(stream out)).
Lemma word_value out:read_word(word out)=Some out.
Proof. unfold word,PRAMPortSerial.input;rewrite data_renamed;induction out;cbn [stream PRAMPortData.datum read_word];
 rewrite known;[reflexivity|now rewrite IHout]. Qed.
Definition observe (g:graph (PRAMFiniteVerifier.symbol a m c) Datatypes.unit):option(list bool):=
 match g with equation t(var _)=>read_word t|_=>None end.
Lemma readback out:observe(place(code a m c)(PRAMPortSerial.result out))=Some out.
Proof. exact(word_value out). Qed.
End Decode.
