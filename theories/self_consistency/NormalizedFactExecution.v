(** Serialization and binary labels of actual Horn facts, with all written
    scopes, contexts, annotations and scripts measured. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes
  PositiveNormalizationSerialization NormalizedHornRules NormalizedHornProgramBounds
  StructuralSerializationExecution ProofBinaryEncodingExecution.
Module NormalizedFactExecution.
Import ListNotations ContextLookupCodes.ContextLookupCodes ExplicitRuleCodes.ExplicitRuleCodes
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  NormalizedHornRules.NormalizedHornRules StructuralSerializationExecution.StructuralSerializationExecution.
Definition judgment_run j:=match j with
  | @ContextJudgment n G=>unary GEmpty (pair (nat_run n) (context_run G))
  | @TypingJudgment n G t A=>unary CVar
      (pair (nat_run n) (pair (context_run G) (pair (term_run t) (term_run A))))
  | @EqualityJudgment n G t u A=>unary ERefl
      (pair (nat_run n) (pair (context_run G) (pair (term_run t) (pair (term_run u) (term_run A)))))
  end.
Theorem judgment_value j : fst (judgment_run j)=encode_judgment j.
Proof. destruct j;cbn [judgment_run encode_judgment unary pair atom fst];
  rewrite ?nat_value,?context_value,?term_value;reflexivity. Qed.
Ltac fields HF F := repeat match goal with
  | |- context [snd (nat_run ?x)]=>let H:=fresh "HN" in let z:=fresh "z" in
      pose proof (nat_field x F ltac:(lia)) as H;
      remember (snd (nat_run x)) as z in *
  | |- context [snd (term_run ?t)]=>let H:=fresh "HT" in let z:=fresh "z" in
      pose proof (term_field _ t F ltac:(lia)) as H;
      remember (snd (term_run t)) as z in *
  | |- context [snd (context_run ?G)]=>let H:=fresh "HG" in let z:=fresh "z" in
      pose proof (context_field _ G F ltac:(lia)) as H;
      remember (snd (context_run G)) as z in * end.
Theorem judgment_work j F : code_size (encode_judgment j)<=F->
  snd (judgment_run j)<=256*(NormalizedHornProgramBounds.magnitude F+1).
Proof. intro HF;destruct j;cbn [encode_judgment code_size] in HF;
  cbn [judgment_run unary pair atom snd];fields HF F;unfold field_budget in *;lia. Qed.
Definition fact_run j:=match j with
  | Judgment j=>unary CVar (judgment_run j)
  | @ReadNormal n t d v=>unary CAbstraction
      (pair (nat_run n) (pair (term_run t) (pair (normal_run d) (term_run v))))
  | @ReadAtomic n t d v=>unary CApplication
      (pair (nat_run n) (pair (term_run t) (pair (atomic_run d) (term_run v)))) end.
Theorem fact_value j : fst (fact_run j)=encode_fact j.
Proof. destruct j;cbn [fact_run encode_fact unary pair atom fst];
  rewrite ?judgment_value,?nat_value,?term_value;
  rewrite ?(proj1 script_values),?(proj1 (proj2 script_values));reflexivity. Qed.
Theorem fact_work j F : code_size (encode_fact j)<=F->
  snd (fact_run j)<=512*(NormalizedHornProgramBounds.magnitude F+1).
Proof.
  intro HF;destruct j;cbn [encode_fact code_size] in HF;cbn [fact_run unary pair atom snd].
  - pose proof (judgment_work j F ltac:(lia));lia.
  - rewrite (proj1 script_work);fields HF F;unfold field_budget in *;
      pose proof (proj1 (NormalizedHornProgramBounds.magnitude_inflates F));lia.
  - rewrite (proj1 (proj2 script_work));fields HF F;unfold field_budget in *;
      pose proof (proj1 (NormalizedHornProgramBounds.magnitude_inflates F));lia.
Qed.
Definition label_run j : nat*nat:=let c:=fact_run j in
  let r:=ProofBinaryEncodingExecution.encode_run (fst c) in (fst r,2+snd c+snd r).
Theorem label_value j : fst (label_run j)=label j.
Proof. unfold label_run,label;cbn [fst];rewrite ProofBinaryEncodingExecution.encode_value,fact_value;reflexivity. Qed.
Definition label_budget F:=1024*(NormalizedHornProgramBounds.magnitude F+F+2)^2.
Theorem label_work j F : code_size (encode_fact j)<=F->snd (label_run j)<=label_budget F.
Proof.
  intro HF;unfold label_run;cbn [snd];pose proof (fact_work j F HF) as HC.
  pose proof (ProofBinaryEncodingExecution.encode_work (fst (fact_run j))) as HB.
  rewrite fact_value in HB|-*.
  assert (HQ:(code_size (encode_fact j)+1)^2<=(F+1)^2) by (apply Nat.pow_le_mono_l;lia).
  unfold label_budget;set (M:=NormalizedHornProgramBounds.magnitude F) in *;
    cbn [Nat.pow] in *;nia.
Qed.
Fixpoint labels_run xs : list nat*nat:=match xs with
  | []=>([],1)|x::xs=>let a:=label_run x in let b:=labels_run xs in
      (fst a::fst b,2+snd a+snd b) end.
Theorem labels_value xs : fst (labels_run xs)=map label xs.
Proof. induction xs;cbn [labels_run map fst];[reflexivity|rewrite label_value,IHxs;reflexivity]. Qed.
Theorem labels_work xs F : Forall (fun j=>code_size (encode_fact j)<=F) xs->
  snd (labels_run xs)<=1+length xs*(2+label_budget F).
Proof. intro H;induction H;cbn [labels_run snd length];[lia|].
  pose proof (label_work x F H);nia. Qed.
End NormalizedFactExecution.
Print Assumptions NormalizedFactExecution.fact_value.
Print Assumptions NormalizedFactExecution.fact_work.
Print Assumptions NormalizedFactExecution.label_value.
Print Assumptions NormalizedFactExecution.label_work.
Print Assumptions NormalizedFactExecution.labels_value.
Print Assumptions NormalizedFactExecution.labels_work.
