(** Measured implementation of the original tree-to-binary-number codec. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat PArith.Pnat NArith.NArith Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec.
Module ProofBinaryEncodingExecution.
Import ListNotations.
Fixpoint append_run (xs ys:list bool) : list bool*nat:=match xs with
  | []=>(ys,1)|x::xs=>let r:=append_run xs ys in (x::fst r,2+snd r) end.
Lemma append_value xs ys : fst (append_run xs ys)=xs++ys.
Proof. induction xs;cbn [append_run fst app];congruence. Qed.
Lemma append_work xs ys : snd (append_run xs ys)=2*length xs+1.
Proof. induction xs;cbn [append_run snd length];lia. Qed.
Fixpoint binary_run c : list bool*nat:=match c with
  | Atom t=>(false::ProofBinaryCodec.tag_bits t,7)
  | Pair a b=>let ar:=binary_run a in let br:=binary_run b in
      let r:=append_run (fst ar) (fst br) in (true::fst r,2+snd ar+snd br+snd r) end.
Theorem binary_value c : fst (binary_run c)=ProofBinaryCodec.binary c.
Proof. induction c;cbn [binary_run fst ProofBinaryCodec.binary];[reflexivity|].
  rewrite append_value,IHc1,IHc2;reflexivity. Qed.
Theorem binary_work c : snd (binary_run c)<=32*code_size c^2.
Proof. induction c as [t|a IHa b IHb];cbn [binary_run snd code_size];[cbn [Nat.pow];lia|].
  rewrite append_work,binary_value;pose proof (proj2 (ProofBinaryCodec.binary_size a));cbn [Nat.pow] in *;nia. Qed.
Fixpoint pack_run (xs:list bool) : positive*nat:=match xs with
  | []=>(xH,1)|b::xs=>let r:=pack_run xs in
      ((if b then xI else xO) (fst r),2+snd r) end.
Lemma pack_value xs : fst (pack_run xs)=ProofBinaryCodec.pack xs.
Proof. induction xs;cbn [pack_run ProofBinaryCodec.pack fst];[reflexivity|].
  rewrite IHxs;destruct a;reflexivity. Qed.
Lemma pack_work xs : snd (pack_run xs)=2*length xs+1.
Proof. induction xs;cbn [pack_run snd length];lia. Qed.
Fixpoint number_run p : nat*nat:=match p with
  | xH=>(1,1)|xO p=>let r:=number_run p in (2*fst r,2+snd r)
  | xI p=>let r:=number_run p in (2*fst r+1,3+snd r) end.
Lemma number_value p : fst (number_run p)=Pos.to_nat p.
Proof. induction p;cbn [number_run fst];rewrite ?IHp,?Pos2Nat.inj_xO,?Pos2Nat.inj_xI;lia. Qed.
Lemma number_work p : snd (number_run p)<=3*ProofBinaryCodec.positive_length p.
Proof. induction p;cbn [number_run snd ProofBinaryCodec.positive_length];lia. Qed.
Definition encode_run c : nat*nat:=let b:=binary_run c in let p:=pack_run (fst b) in
  let n:=number_run (fst p) in (fst n,3+snd b+snd p+snd n).
Theorem encode_value c : fst (encode_run c)=ProofBinaryCodec.encode c.
Proof. unfold encode_run;cbn [fst];rewrite number_value,pack_value,binary_value;reflexivity. Qed.
Theorem encode_work c : snd (encode_run c)<=64*(code_size c+1)^2.
Proof.
  unfold encode_run;cbn [snd];rewrite pack_work.
  pose proof (number_work (fst (pack_run (fst (binary_run c))))) as HN.
  rewrite pack_value,ProofBinaryCodec.pack_length,binary_value in HN.
  rewrite pack_value,binary_value;pose proof (binary_work c) as HB.
  pose proof (proj2 (ProofBinaryCodec.binary_size c));cbn [Nat.pow] in *;nia.
Qed.
End ProofBinaryEncodingExecution.
Print Assumptions ProofBinaryEncodingExecution.binary_value.
Print Assumptions ProofBinaryEncodingExecution.binary_work.
Print Assumptions ProofBinaryEncodingExecution.encode_value.
Print Assumptions ProofBinaryEncodingExecution.encode_work.
