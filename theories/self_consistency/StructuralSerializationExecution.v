(** Measured construction of the existing binary-label annotated tree codes.
    Numerical conversion follows the original unary interface; it is charged,
    while word arithmetic follows the established Runtime convention. *)
From Stdlib Require Import Lists.List Arith.PeanoNat PArith.Pnat NArith.NArith NArith.Nnat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes
  ProofBinaryExecution PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds PositiveNormalizationSourceInput NormalizedHornProgramBounds.
Module StructuralSerializationExecution.
Import ContextLookupCodes.ContextLookupCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationSourceInput.PositiveNormalizationSourceInput.

Definition atom t : code*nat:=(Atom t,1).
Definition pair (a b:code*nat) : code*nat:=(Pair (fst a) (fst b),1+snd a+snd b).
Definition unary t a:=pair (atom t) a.
Definition binary t a b:=pair (atom t) (pair a b).
Fixpoint positive_run p : code*nat:=match p with
  | xH=>atom POne|xO p=>unary PEven (positive_run p)|xI p=>unary POdd (positive_run p) end.
Lemma positive_value p : fst (positive_run p)=encode_positive p.
Proof. induction p;cbn [positive_run atom unary pair encode_positive fst];congruence. Qed.
Lemma positive_work p : snd (positive_run p)=code_size (encode_positive p).
Proof. induction p;cbn [positive_run atom unary pair encode_positive snd code_size];lia. Qed.
Definition nat_run n : code*nat:=let r:=ProofBinaryExecution.number_run n in
  let c:=match fst r with N0=>atom NZero|Npos p=>positive_run p end in
  (fst c,1+snd r+snd c).
Theorem nat_value n : fst (nat_run n)=encode_nat n.
Proof. unfold nat_run,encode_nat;rewrite ProofBinaryExecution.number_value;
  destruct (N.of_nat n);cbn [fst];[reflexivity|apply positive_value]. Qed.
Theorem nat_work n : snd (nat_run n)<=8*(n+1).
Proof.
  unfold nat_run;rewrite ProofBinaryExecution.number_value;cbn [snd];
    rewrite ProofBinaryExecution.number_work.
  pose proof (Nat2N.id n) as H;destruct (N.of_nat n) as [|p] eqn:E.
  - cbn [atom snd N.to_nat] in *;lia.
  - rewrite positive_work;pose proof (positive_code_value_bound p);
      change (Pos.to_nat p=n) in H;lia.
Qed.
Fixpoint fin_run {n} (i:Fin n) : nat*nat:=match i with
  | fzero=>(0,1)|fsucc j=>let r:=fin_run j in (S (fst r),1+snd r) end.
Lemma fin_value n (i:Fin n) : fst (fin_run i)=fin_number i.
Proof. induction i;cbn [fin_run fin_number fst];congruence. Qed.
Lemma fin_work n (i:Fin n) : snd (fin_run i)=indexSize i.
Proof. induction i;cbn [fin_run indexSize snd];lia. Qed.
Definition index_run {n} (i:Fin n) : code*nat:=let r:=fin_run i in
  let c:=nat_run (fst r) in (fst c,1+snd r+snd c).
Lemma index_value n (i:Fin n) : fst (index_run i)=encode_nat (fin_number i).
Proof. unfold index_run;cbn [fst];rewrite nat_value,fin_value;reflexivity. Qed.
Lemma index_work n (i:Fin n) : snd (index_run i)<=10*indexSize i.
Proof. unfold index_run;cbn [snd];rewrite fin_work;
  pose proof (nat_work (fst (fin_run i)));rewrite fin_value in *;
  pose proof (fin_number_indexSize _ i);lia. Qed.
Fixpoint term_run {n} (t:Term nat n) : code*nat:=match t with
  | 𝓤 r=>unary TSort (nat_run r)|var i=>unary TVar (index_run i)
  | Π A B=>binary TPi (term_run A) (term_run B)
  | lam A b=>binary TLam (term_run A) (term_run b)
  | app f u=>binary TApp (term_run f) (term_run u) end.
Theorem term_value n (t:Term nat n) : fst (term_run t)=encode_term t.
Proof. induction t;cbn [term_run unary binary pair atom fst encode_term];
  rewrite ?nat_value,?index_value;congruence. Qed.
Theorem term_work n (t:Term nat n) : snd (term_run t)<=16*encodingSize t.
Proof.
  induction t;cbn [term_run unary binary pair atom snd encodingSize];try lia.
  - match goal with |-context[snd (nat_run ?r)]=>pose proof (nat_work r) end;lia.
  - pose proof (index_work _ f);lia.
Qed.
Fixpoint context_run {n} (G:Ctx nat n) : code*nat:=match G with
  | ε=>atom GEmpty|G&A=>binary GExtend (context_run G) (term_run A) end.
Theorem context_value n (G:Ctx nat n) : fst (context_run G)=encode_ctx G.
Proof. induction G as [|n G IH A];[reflexivity|].
  change (Pair (Atom GExtend) (Pair (fst (context_run G)) (fst (term_run A)))=
    Pair (Atom GExtend) (Pair (encode_ctx G) (encode_term A))).
  rewrite IH,term_value;reflexivity. Qed.
Theorem context_work n (G:Ctx nat n) : snd (context_run G)<=16*(context_weight G+1).
Proof. induction G;cbn [context_run binary pair atom snd context_weight];[lia|].
  pose proof (term_work _ t);lia. Qed.

Fixpoint normal_run d : code*nat:=match d with
  | NAtomic a=>unary CVar (atomic_run a)
  | NLambda a b=>binary CAbstraction (normal_run a) (normal_run b)
  | NExpand w q=>binary CConversion (weak_run w) (normal_run q) end
with atomic_run a : code*nat:=match a with
  | ASort=>atom TSort|AVar=>atom TVar
  | AProduct a b=>binary TPi (normal_run a) (normal_run b)
  | AApplication f u=>binary TApp (atomic_run f) (normal_run u) end
with weak_run w : code*nat:=match w with
  | WBeta a u=>binary SContract (normal_run a) (normal_run u)
  | WFunction w=>unary SAppLeft (weak_run w) end.
Theorem script_values :
  (forall d,fst (normal_run d)=encodeN d) /\
  (forall a,fst (atomic_run a)=encodeA a) /\
  (forall w,fst (weak_run w)=encodeW w).
Proof. apply certificates_induction;intros;
  cbn [normal_run atomic_run weak_run unary binary pair atom fst encodeN encodeA encodeW];congruence. Qed.
Theorem script_work :
  (forall d,snd (normal_run d)=code_size (encodeN d)) /\
  (forall a,snd (atomic_run a)=code_size (encodeA a)) /\
  (forall w,snd (weak_run w)=code_size (encodeW w)).
Proof. apply certificates_induction;intros;
  cbn [normal_run atomic_run weak_run unary binary pair atom snd encodeN encodeA encodeW code_size];lia. Qed.

Definition field_budget F:=32*(NormalizedHornProgramBounds.magnitude F+1).
Lemma nat_field x F : code_size (encode_nat x)<=F->snd (nat_run x)<=field_budget F.
Proof. intro H;pose proof (nat_work x);pose proof (NormalizedHornProgramBounds.numeric_field x F H);
  pose proof (proj2 (NormalizedHornProgramBounds.magnitude_inflates F));unfold field_budget;lia. Qed.
Lemma term_field n (t:Term nat n) F : code_size (encode_term t)<=F->snd (term_run t)<=field_budget F.
Proof. intro H;pose proof (term_work _ t);pose proof (NormalizedHornProgramBounds.term_field _ t F H);
  unfold field_budget;lia. Qed.
Lemma context_field n (G:Ctx nat n) F : code_size (encode_ctx G)<=F->snd (context_run G)<=field_budget F.
Proof. intro H;pose proof (context_work _ G);pose proof (NormalizedHornProgramBounds.context_field _ G F H);
  unfold field_budget;lia. Qed.
End StructuralSerializationExecution.
Print Assumptions StructuralSerializationExecution.nat_value.
Print Assumptions StructuralSerializationExecution.nat_work.
Print Assumptions StructuralSerializationExecution.term_value.
Print Assumptions StructuralSerializationExecution.term_work.
Print Assumptions StructuralSerializationExecution.context_value.
Print Assumptions StructuralSerializationExecution.context_work.
Print Assumptions StructuralSerializationExecution.script_values.
Print Assumptions StructuralSerializationExecution.script_work.
