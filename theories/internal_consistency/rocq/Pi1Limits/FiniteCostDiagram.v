(** Pay once for each listed atom and assignment. Atomic codes themselves
    need no decoding. Repeated occurrences may repeat a factor in the pack. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Uniform Require Import FiniteTable.
From Uniform Require Validation.
From Robinson Require Import FiniteFold.
From FiniteReflection Require Diagram Reading Specialize.
From CutTransfer Require Prefix Transfer.
From AppendixA Require FiniteCodes.
From Pi1Limits Require DiagramReplay FiniteCost FiniteCostEval.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Module T:=Diagram.T.
Module D:=Diagram.D.

Definition vocabulary g p := DiagramReplay.guard_atoms g++DiagramReplay.atoms p.
Definition highest xs := fold_right Nat.max 0 (map T.id xs).
Definition width k g p :=
 let xs:=vocabulary g p in Nat.max (Specialize.size k g p) (Nat.max(highest xs)(length xs)).
Definition keys k xs L := flat_map(fun p=>map(address(T.id p))
   (filter (FiniteCostEval.at_word k p)(seq 0 (S L))))xs.
Definition data k xs L := pack(FiniteCost.period L)(keys k xs L).

Lemma listed xs p (hit:In p xs) : T.id p <= highest xs.
Proof.
 induction xs as [|a rest ih];[contradiction|].
 destruct hit as [<-|hit];cbn [highest map fold_right];[apply Nat.le_max_l|].
 eapply Nat.le_trans;[apply ih,hit|apply Nat.le_max_r].
Qed.
Lemma occurs k xs L p e (hit:In p xs)(word:e<=L):
 In(address(T.id p)e)(keys k xs L) <-> T.den k e p.
Proof.
 unfold keys;rewrite in_flat_map;split.
 - intros [a [inside key]]. apply in_map_iff in key as [i [eqn seen]].
   apply address_inj in eqn as [same ->]. apply T.id_inj in same;subst.
   apply filter_In in seen as [_ ok];now apply FiniteCostEval.word_exact.
 - intro yes;exists p;split;[exact hit|]. apply in_map,filter_In;split.
   + apply in_seq;lia.
   + now apply FiniteCostEval.word_exact.
Qed.
Lemma keys_fit k xs L (fit:highest xs<=L):
 Forall(fun i=>i<=address L L)(keys k xs L).
Proof.
 apply Forall_forall;intros i key. apply in_flat_map in key as [p [hit row]].
 apply in_map_iff in row as [j [<- seen]];apply filter_In in seen as [seen _].
 apply in_seq in seen;pose proof(listed _ _ hit);unfold address;nia.
Qed.
Lemma count k xs L : length(keys k xs L)<=length xs*S L.
Proof.
 induction xs as [|p rest ih];[reflexivity|]. change (length(map(address(T.id p))(filter(FiniteCostEval.at_word k p)(seq 0(S L)))++keys k rest L)<=S L+length rest*S L).
 rewrite length_app,length_map. pose proof(filter_length_le(FiniteCostEval.at_word k p)(seq 0(S L))).
 rewrite length_seq in H;lia.
Qed.
Theorem atom k xs L (fit:highest xs<=L):
 DiagramReplay.represented k (FiniteCost.period L)(data k xs L)L xs.
Proof.
 intros p hit e word. unfold Validation.entry,data.
 rewrite(read_pack _ (address L L)).
 - now apply occurs.
 - apply factorial_positive.
 - pose proof(listed _ _ hit);unfold address;nia.
 - intros;apply factorial_multiple;assumption.
 - now apply keys_fit.
Qed.
Theorem cost k xs L (ids:highest xs<=L)(len:length xs<=S L):
 data k xs L<=FiniteCost.bill L.
Proof.
 unfold data,FiniteCost.bill;eapply Nat.le_trans;[|apply Nat.le_max_r].
 eapply Nat.le_trans;[apply D.pack_limit,keys_fit,ids|].
 apply Nat.pow_le_mono_r;[unfold divisor;lia|].
 eapply Nat.le_trans;[apply count|now apply Nat.mul_le_mono_r].
Qed.
Definition period k g p := FiniteCost.period(width k g p).
Definition payload k g p := data k (vocabulary g p)(width k g p).
Theorem represented k g p :
 DiagramReplay.represented k (period k g p)(payload k g p)(width k g p)(vocabulary g p).
Proof. apply atom;unfold width;lia. Qed.
Theorem refute k b p (bad:~T.den k 0 p):
 @derives 0 [] (neg(Reading.close(Prefix.stage b)p)).
Proof.
 eapply DiagramReplay.refute;[apply represented|unfold width;apply Nat.le_max_l|exact bad].
Qed.
Definition typed k b p (bad:~T.den k 0 p):
 Transfer.closed_at(sentence_translation(neg(Reading.close(Prefix.stage b)p))) :=
 DirectRTheorem7.Theorem7.effective_deduction _ (refute k b p bad).
Print Assumptions represented.
Print Assumptions cost.
Print Assumptions refute.
Print Assumptions typed.
