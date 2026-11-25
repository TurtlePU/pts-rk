(** Construct and serialize the literal history, copying every stored field.
    The complete code tree and its original binary encoding are measured. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec
  PositiveNormalizationExecutionTrace StructuralSerializationExecution ProofBinaryEncodingExecution.
Module HistorySerializationExecution.
Import ListNotations PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  StructuralSerializationExecution.StructuralSerializationExecution.
Definition exact (c:code) (r:code*nat):=fst r=c /\ snd r=code_size c.
Lemma atom_exact t : exact (Atom t) (atom t).
Proof. split;reflexivity. Qed.
Lemma pair_exact a b x y : exact a x->exact b y->exact (Pair a b) (pair x y).
Proof. intros [EX HX] [EY HY];split;cbn [pair fst snd code_size];[congruence|lia]. Qed.
Fixpoint copy_run c : code*nat:=match c with
  | Atom t=>atom t|Pair a b=>pair (copy_run a) (copy_run b) end.
Theorem copy_exact c : exact c (copy_run c).
Proof. induction c;cbn [copy_run];[apply atom_exact|apply pair_exact;assumption]. Qed.
Fixpoint fields_run fs : code*nat:=match fs with
  | []=>atom GEmpty|f::fs=>pair (copy_run f) (fields_run fs) end.
Theorem fields_exact fs : exact (encode_fields fs) (fields_run fs).
Proof. induction fs;cbn [encode_fields fields_run];[apply atom_exact|apply pair_exact;auto using copy_exact]. Qed.
Fixpoint history_run h : code*nat:=match h with Call k fs cs=>
  pair (copy_run (encode_kind k)) (pair (fields_run fs)
    ((fix go (xs:list history) : code*nat:=match xs with
      | []=>atom GEmpty|x::xs=>pair (history_run x) (go xs) end) cs)) end.
Theorem history_exact h : exact (encode_history h) (history_run h).
Proof.
  revert h;apply history_induction;intros k fs cs H.
  cbn [encode_history history_run];apply pair_exact;[apply copy_exact|].
  apply pair_exact;[apply fields_exact|].
  induction H as [|h hs HH HT IH];cbn;[apply atom_exact|apply pair_exact;assumption].
Qed.
Definition binary_run h : nat*nat:=let c:=history_run h in
  let b:=ProofBinaryEncodingExecution.encode_run (fst c) in (fst b,2+snd c+snd b).
Theorem binary_value h : fst (binary_run h)=ProofBinaryCodec.encode (encode_history h).
Proof. unfold binary_run;cbn [fst];rewrite ProofBinaryEncodingExecution.encode_value,(proj1 (history_exact h));reflexivity. Qed.
Theorem binary_work h : snd (binary_run h)<=128*(code_size (encode_history h)+1)^2.
Proof.
  pose proof (ProofBinaryEncodingExecution.encode_work (fst (history_run h))) as HB.
  destruct (history_exact h) as [EV HW];rewrite EV in HB.
  unfold binary_run;cbn [snd];rewrite EV,HW;cbn [Nat.pow] in *;nia.
Qed.
End HistorySerializationExecution.
Print Assumptions HistorySerializationExecution.history_exact.
Print Assumptions HistorySerializationExecution.binary_value.
Print Assumptions HistorySerializationExecution.binary_work.
