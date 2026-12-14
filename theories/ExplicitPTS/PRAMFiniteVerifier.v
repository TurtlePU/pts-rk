From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates NetRateAlgebra NetChosenLayout NetFullRun
 NetPortVerifier PRAMSerialRates PRAMSerialVerifier PRAMSerialBudget PRAMPortSerial PRAMPortBook
 PRAMFiniteSymbol PRAMPortSymbolCode RAMPortGraph RAMPortInjection RAMPortTrace.
Import ListNotations.
Set Universe Polymorphism.
Section Checker.
Variable a:NetChosenLayout.coefficients.
Variable mode:bool.
Variable c:nat.
Definition codes:=PRAMPortBook.alphabet a mode c.
Definition symbol:=PRAMFiniteSymbol.symbol codes.
Definition labels:=PRAMFiniteSymbol.labels codes.
Definition code:=PRAMFiniteSymbol.encode symbol_dec codes NetPortVerifier.positive.
Definition positive:=PRAMFiniteSymbol.positive codes.
Definition arity:=PRAMFiniteSymbol.arity codes NetPortVerifier.arity.
Definition table:=PRAMFiniteSymbol.table symbol_dec codes NetPortVerifier.positive(PRAMPortSerial.rules a mode c).
Theorem finite:forall s:symbol,In s labels.
Proof. exact(PRAMFiniteSymbol.finite codes). Qed.
Theorem signature:rules_well_formed positive arity table(PRAMPortBook.bound a mode c).
Proof. exact(PRAMFiniteSymbol.signature symbol_dec codes NetPortVerifier.positive NetPortVerifier.arity
 (PRAMPortSerial.rules a mode c)(PRAMPortBook.installed a mode c)(PRAMPortBook.bound a mode c)(PRAMPortBook.signature a mode c)). Qed.
Definition reaches start out d w:=RAMPortTrace.path positive table(place code start)d w(place code(PRAMPortSerial.result out)).
Lemma trace start out d w:PRAMPortSerial.reaches a mode c start out d w->reaches start out d w.
Proof. exact(PRAMFiniteSymbol.path symbol_dec codes NetPortVerifier.positive NetPortVerifier.arity
 (PRAMPortSerial.rules a mode c)(PRAMPortBook.installed a mode c)(PRAMPortBook.bound a mode c)(PRAMPortBook.signature a mode c)
 start(PRAMPortSerial.result out)d w). Qed.
Definition answers s:=PRAMSerialBudget.answer(reaches s).
Lemma transport s goal d w:PRAMPortSerial.answers a mode c s goal d w->answers s goal d w.
Proof. intros [out[r[v[Go E]]]];exists out,r,v;split;[now apply trace|exact E]. Qed.
Definition balanced C d:=forall ws t,let n:=length ws in let h:=Nat.log2_up n in let z:=physical_size c n in
 regular h t->NetWords.words t=map stream ws++repeat Blank (2^h-n)->Forall(fun x:list bool=>length x<=NetBits.width c n)ws->
 answers(PRAMPortSerial.bank t)(verdict mode(map number ws))(C*scale z^d)(base mode z*(C*scale z^d)).
Definition serial K d:=
 (forall ws,let n:=length ws in Forall(fun w:list bool=>length w<=NetBits.width c n)ws ->
  answers(PRAMPortSerial.serial_words ws)(verdict mode(map number ws))(K*(n+1))(K*word_base mode n*level n^d)) /\
 (forall ws,let n:=length ws in Forall(fun w:list bool=>length w=NetBits.width c n)ws ->
  answers(PRAMPortSerial.serial_bits c(concat ws))(verdict mode(map number ws))(K*(length(concat ws)+1))(K*word_base mode n*level n^d)) /\
 forall input,let B:=length input in
  answers(PRAMPortSerial.serial_bits c input)(encoded mode c input)(K*(B+1))(K*word_base mode B*level B^d).
Theorem endpoints A d:2<=c->PRAMPortSerial.balanced a mode c A d->exists K,balanced A d /\ serial K(S d).
Proof.
 intros C Run;destruct(PRAMPortSerial.serial_from_balanced _ _ _ _ _ C Run)as [K[W[G I]]].
 exists K;split;[intros ws t n h z R E F;apply transport,Run;assumption|split;[intros ws n F;apply transport,W,F|]].
 split;[intros ws n F;apply transport,G,F|intro input;apply transport,I].
Qed.
End Checker.
