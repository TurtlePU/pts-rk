From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetChosenLayout NetHostTemplates NetFrontPorts
 NetCircuitSymbols NetPortVerifier NetPortBoundary PRAMPortData PRAMPortAlphabet PRAMFiniteAlphabet
 PRAMFiniteSymbol PRAMFiniteVerifier PRAMPortSerial PRAMPortBook PRAMPortSymbolCode PRAMFiniteOutput
 PRAMPortSignature RAMPortGraph RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Section Counting.
Variable a:NetChosenLayout.coefficients.
Variable m:bool.
Variable c:nat.
Definition declared s:=In s(codes a m c).
Definition one_out(g:graph (PRAMFiniteVerifier.symbol a m c) Datatypes.unit):=free_names g=[tt] /\bound_linear g /\
 graph_arity(PRAMFiniteVerifier.arity a m c)g=true /\ exposed g.
Lemma transfer g:Forall declared(graph_symbols g)->NetPortBoundary.one_out g->one_out(place(code a m c)g).
Proof.
 intros Known [W [B [Ar Ex]]];unfold one_out;rewrite boundary,bound_wires,visible.
 unfold PRAMFiniteVerifier.arity,code;rewrite (PRAMFiniteSymbol.interfaces symbol_dec (codes a m c)NetPortVerifier.positive NetPortVerifier.arity g).
 - auto.
 - exact(proj1(Forall_forall _ _)Known).
Qed.
Lemma on_front s:In s(front(parameters a m c)(source a m c))->declared s.
Proof. unfold declared,codes,PRAMPortBook.alphabet,PRAMFiniteAlphabet.alphabet;intro H;apply in_or_app;left;apply in_or_app;right;exact H. Qed.
Lemma start_ok:declared(Host NetHostTemplates.start).
Proof. apply on_front,PRAMPortAlphabet.host_named. Qed.
Lemma word_ok k:declared(Word k). Proof. apply on_front,word_named. Qed.
Lemma bit_ok k:declared(Bits k). Proof. apply on_front,bit_named. Qed.
Lemma value_ok:declared(NetPortVerifier.circuit NetCircuitSymbols.Value).
Proof. apply on_front,(signal_named _ _ _ NetHostTemplates.value);reflexivity. Qed.
Lemma head_ok h:declared(NetPortVerifier.data h). Proof. apply PRAMFiniteOutput.data_named. Qed.
Local Opaque declared.
Ltac decompose:=repeat match goal with
 | |- _ /\ _=>split
 | |- Forall _ (_++_)=>apply Forall_app;split
 | |- Forall _ (_::_)=>constructor
 | |- Forall _ []=>constructor
 end.
Lemma data_ok x:Forall declared(term_symbols(input x)).
Proof.
 unfold input;induction x;cbn [PRAMPortData.datum term_symbols flat_map List.app];rewrite ?Forall_app;
 decompose;auto using head_ok.
Qed.
Lemma start_labels:Forall declared(term_symbols initial).
Proof. constructor;[apply start_ok|constructor]. Qed.
Lemma bank t:wires t=[]->one_out(place(code a m c)(PRAMPortSerial.bank t)).
Proof.
 intro H;apply transfer;[|apply bank_interface,H];unfold PRAMPortSerial.bank;
 cbn [graph_symbols term_symbols flat_map List.app];decompose;auto using value_ok,data_ok,start_ok,start_labels.
Qed.
Lemma words ws:one_out(place(code a m c)(PRAMPortSerial.serial_words ws)).
Proof.
 apply transfer;[|apply serial_word_interface];unfold serial_words,word_state,word_frame,body;
 cbn [graph_symbols term_symbols flat_map map List.app];fold(input(chain(map stream ws)));
 rewrite ?Forall_app;decompose;auto using data_ok,word_ok,start_ok,start_labels,head_ok.
Qed.
Lemma bits bs:one_out(place(code a m c)(PRAMPortSerial.serial_bits c bs)).
Proof.
 apply transfer;[|apply serial_bit_interface];unfold serial_bits,bit_state,boundary_state,bit_frame,body;
 cbn [graph_symbols term_symbols flat_map map List.app];fold(input(stream bs));fold(input(stream []));fold(input(unary 0));
 fold(input(unary(gapleft 0)));fold(input(unary(width c 0)));rewrite ?Forall_app;
 decompose;auto using data_ok,bit_ok,start_ok,start_labels,head_ok.
Qed.
Lemma result bs:one_out(place(code a m c)(PRAMPortSerial.result bs)).
Proof. apply transfer;[|apply answer_interface];change(Forall declared(term_symbols(input(stream bs))++[]));rewrite app_nil_r;apply data_ok. Qed.
Lemma head_only bs:size(place(code a m c)(serial_bits c bs))=length bs+size(place(code a m c)(serial_bits c [])).
Proof. rewrite !allocation;apply one_ended. Qed.
End Counting.
