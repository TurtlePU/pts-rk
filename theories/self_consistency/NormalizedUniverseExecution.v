(** Literal finite enumeration with measured binary and structural parsing.
    Rejecting an oversized raw code before parsing is extensionally the
    original re-encoding gate, by the proved partial-inverse property. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ProofBinaryCodec
  ProofBinaryExecution ExplicitReconstructionExecution NormalizedHornRules
  NormalizedHornUniverse NormalizedInstanceDecoding.
Module NormalizedUniverseExecution.
Import ListNotations NormalizedHornRules.NormalizedHornRules
  NormalizedHornUniverse.NormalizedHornUniverse
  NormalizedInstanceDecoding.NormalizedInstanceDecoding.

Definition candidate_run F p : list instance*nat:=
  let d:=ProofBinaryExecution.decode_run p in
  match fst d with
  | None=>([],4+snd d)
  | Some c=>let s:=ExplicitReconstructionExecution.size_run c in
      if Nat.leb (fst s) F then
        let i:=instance_run c in
        (match fst i with Some i=>[i]|None=>[] end,8+snd d+snd s+snd i)
      else ([],6+snd d+snd s)
  end.
Theorem candidate_value F p : fst (candidate_run F p)=candidates_at F p.
Proof.
  unfold candidate_run,candidates_at,decode_number;rewrite ProofBinaryExecution.decode_value.
  destruct (ProofBinaryCodec.decode p) as [c|] eqn:E;[|reflexivity].
  cbn [bind];rewrite ExplicitReconstructionExecution.size_value.
  destruct (Nat.leb (code_size c) F) eqn:HS;cbn [fst];rewrite ?instance_value;
    destruct (decode_instance c) as [i|] eqn:HI;try reflexivity;
    rewrite (instance_exact c i HI),HS;reflexivity.
Qed.
Lemma candidate_length F p : length (fst (candidate_run F p))<=1.
Proof. rewrite candidate_value;apply candidate_count. Qed.
Lemma number_length F p : p<code_limit F->ProofBinaryCodec.bitlength p<=6*F+1.
Proof.
  intro HP;destruct p as [|p];[change (0<=6*F+1);lia|].
  pose proof (ProofBinaryCodec.bitlength_lower (S p) ltac:(lia)) as HL.
  destruct (Nat.le_gt_cases (ProofBinaryCodec.bitlength (S p)) (6*F+1));[assumption|].
  assert (HE:2^(6*F+1)<=2^(ProofBinaryCodec.bitlength (S p)-1))
    by (apply Nat.pow_le_mono_r;lia).
  unfold code_limit in HP;lia.
Qed.
Definition candidate_budget F:=32+2*code_limit F+8*(6*F+1)+
  64*4^(6*F+1)+(128*64)*(2^F+F+2)^3.
Theorem candidate_work F p : p<code_limit F->snd (candidate_run F p)<=candidate_budget F.
Proof.
  intro HP;pose proof (number_length F p HP) as HL.
  pose proof (ProofBinaryExecution.decode_work p) as HD.
  assert (HX:4^(ProofBinaryCodec.bitlength p)<=4^(6*F+1)) by (apply Nat.pow_le_mono_r;lia).
  unfold candidate_run;destruct (fst (ProofBinaryExecution.decode_run p)) as [c|] eqn:E;
    [|cbn [snd];unfold candidate_budget;lia].
  rewrite ProofBinaryExecution.decode_value in E.
  pose proof (proj1 (ProofBinaryCodec.decoded_size p c E)) as HC.
  rewrite ExplicitReconstructionExecution.size_value.
  pose proof (ExplicitReconstructionExecution.size_work c) as HS.
  destruct (Nat.leb (code_size c) F) eqn:HB;cbn [snd];[|unfold candidate_budget;lia].
  apply Nat.leb_le in HB;pose proof (instance_work c) as HI.
  assert (HE:2^(code_size c)<=2^F) by (apply Nat.pow_le_mono_r;lia).
  assert (HQ:(2^(code_size c)+code_size c+2)^3<=(2^F+F+2)^3)
    by (apply Nat.pow_le_mono_l;lia).
  unfold candidate_budget;nia.
Qed.

Fixpoint enumerate_run F p fuel : list instance*nat:=match fuel with
  | 0=>([],1)
  | S k=>let a:=candidate_run F p in let b:=enumerate_run F (S p) k in
      (fst a++fst b,4+snd a+length (fst a)+snd b)
  end.
Theorem enumerate_value F fuel : forall p,
  fst (enumerate_run F p fuel)=flat_map (candidates_at F) (seq p fuel).
Proof. induction fuel;intro p;cbn [enumerate_run seq flat_map fst];[reflexivity|].
  rewrite candidate_value,IHfuel;reflexivity. Qed.
Theorem enumerate_work F fuel : forall p,p+fuel<=code_limit F->
  snd (enumerate_run F p fuel)<=1+fuel*(5+candidate_budget F).
Proof.
  induction fuel;intros p HP;cbn [enumerate_run snd];[lia|].
  pose proof (candidate_work F p ltac:(lia)) as HW.
  pose proof (candidate_length F p) as HC.
  pose proof (IHfuel (S p) ltac:(lia)) as HT;nia.
Qed.
Definition universe_run F:=enumerate_run F 0 (code_limit F).
Theorem universe_value F : fst (universe_run F)=universe F.
Proof. apply enumerate_value. Qed.
Theorem universe_work F : snd (universe_run F)<=1+code_limit F*(5+candidate_budget F).
Proof. apply enumerate_work;lia. Qed.
End NormalizedUniverseExecution.
Print Assumptions NormalizedUniverseExecution.candidate_value.
Print Assumptions NormalizedUniverseExecution.candidate_work.
Print Assumptions NormalizedUniverseExecution.universe_value.
Print Assumptions NormalizedUniverseExecution.universe_work.
