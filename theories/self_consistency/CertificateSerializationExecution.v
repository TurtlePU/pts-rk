(** Actual serialization of all original certificate fields, including
    numerical conversion and retained conversion certificates. No field
    encoder is treated as a constant-cost primitive. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  CertificateSerialization StructuralSerializationExecution NormalizedHornProgramBounds
  PositiveNormalizationSyntaxBounds.
Module CertificateSerializationExecution.
Import NativeProofCodes.NativeProofCodes
  StructuralSerializationExecution.StructuralSerializationExecution.

Definition measured (c:code) (r:code*nat) := fst r=c /\
  forall F,code_size c<=F->snd r<=field_budget F*code_size c.
Lemma positive c : 1<=code_size c.
Proof. destruct c;cbn [code_size];lia. Qed.
Lemma budget_positive F : 1<=field_budget F.
Proof. unfold field_budget;lia. Qed.
Lemma atom_measured t : measured (Atom t) (atom t).
Proof. split;[reflexivity|];intros F H;cbn [atom snd code_size];pose proof (budget_positive F);lia. Qed.
Lemma pair_measured a b x y : measured a x->measured b y->measured (Pair a b) (pair x y).
Proof.
  intros [EX HX] [EY HY];split;[cbn [pair fst];congruence|].
  intros F H;cbn [code_size] in H;specialize (HX F ltac:(lia));specialize (HY F ltac:(lia)).
  pose proof (budget_positive F);cbn [pair snd code_size];nia.
Qed.
Lemma nat_measured n : measured (encode_nat n) (nat_run n).
Proof. split;[apply nat_value|];intros F H;pose proof (nat_field n F H);
  pose proof (positive (encode_nat n));nia. Qed.
Lemma term_measured n (t:Term nat n) : measured (encode_term t) (term_run t).
Proof. split;[apply term_value|];intros F H;pose proof (term_field n t F H);
  pose proof (positive (encode_term t));nia. Qed.
Lemma index_measured n (i:Fin n) : measured (encode_nat (fin_number i)) (index_run i).
Proof.
  split;[apply index_value|];intros F H;pose proof (index_work n i);
    pose proof (PositiveNormalizationSyntaxBounds.fin_number_indexSize n i);
    pose proof (NormalizedHornProgramBounds.numeric_field (fin_number i) F H);
    pose proof (proj2 (NormalizedHornProgramBounds.magnitude_inflates F));
    pose proof (positive (encode_nat (fin_number i)));unfold field_budget;nia.
Qed.

Fixpoint step_run {n} (p : StepCode n) : code*nat :=
  match p with
  | Contract A b u => pair (atom SContract) (pair (term_run A) (pair (term_run b) (term_run u)))
  | PiLeft p B => pair (atom SPiLeft) (pair (step_run p) (term_run B))
  | PiRight A p => pair (atom SPiRight) (pair (term_run A) (step_run p))
  | LamLeft p b => pair (atom SLamLeft) (pair (step_run p) (term_run b))
  | LamRight A p => pair (atom SLamRight) (pair (term_run A) (step_run p))
  | AppLeft p u => pair (atom SAppLeft) (pair (step_run p) (term_run u))
  | AppRight f p => pair (atom SAppRight) (pair (term_run f) (step_run p))
  end.
Theorem step_measured n (p:StepCode n) : measured (encode_step p) (step_run p).
Proof. induction p;cbn [encode_step step_run];repeat first [assumption | apply pair_measured | apply atom_measured | apply term_measured | apply nat_measured | apply index_measured]. Qed.
Corollary step_value n (p:StepCode n) : fst (step_run p)=encode_step p.
Proof. exact (proj1 (step_measured n p)). Qed.
Corollary step_work n (p:StepCode n) F : code_size (encode_step p)<=F ->
  snd (step_run p)<=field_budget F*code_size (encode_step p).
Proof. exact (proj2 (step_measured n p) F). Qed.

Fixpoint equality_run {n} (p : EqualityCode n) : code*nat :=
  match p with
  | Refl t => pair (atom ERefl) (term_run t)
  | Reduce p => pair (atom EReduce) (step_run p)
  | Symmetry p => pair (atom ESym) (equality_run p)
  | Transitivity p q => pair (atom ETrans) (pair (equality_run p) (equality_run q))
  end.
Theorem equality_measured n (p:EqualityCode n) : measured (encode_equality p) (equality_run p).
Proof. induction p;cbn [encode_equality equality_run];repeat first [assumption | apply pair_measured | apply atom_measured | apply term_measured | apply nat_measured | apply index_measured | apply step_measured]. Qed.
Corollary equality_value n (p:EqualityCode n) : fst (equality_run p)=encode_equality p.
Proof. exact (proj1 (equality_measured n p)). Qed.
Corollary equality_work n (p:EqualityCode n) F : code_size (encode_equality p)<=F ->
  snd (equality_run p)<=field_budget F*code_size (encode_equality p).
Proof. exact (proj2 (equality_measured n p) F). Qed.

Fixpoint certificate_run {n} (p : Certificate n) : code*nat :=
  match p with
  | SortRule r => pair (atom CSort) (nat_run r)
  | VariableRule i A => pair (atom CVar) (pair (index_run i) (term_run A))
  | ProductRule A B a b p q => pair (atom CProduct) (pair (term_run A) (pair (term_run B) (pair (nat_run a) (pair (nat_run b) (pair (certificate_run p) (certificate_run q))))))
  | AbstractionRule A t B r p q => pair (atom CAbstraction) (pair (term_run A) (pair (term_run t) (pair (term_run B) (pair (nat_run r) (pair (certificate_run p) (certificate_run q))))))
  | ApplicationRule f u A B p q => pair (atom CApplication) (pair (term_run f) (pair (term_run u) (pair (term_run A) (pair (term_run B) (pair (certificate_run p) (certificate_run q))))))
  | ConversionRule t A B r p q e => pair (atom CConversion) (pair (term_run t) (pair (term_run A) (pair (term_run B) (pair (nat_run r) (pair (certificate_run p) (pair (certificate_run q) (equality_run e)))))))
  end.
Theorem certificate_measured n (p:Certificate n) : measured (encode_certificate p) (certificate_run p).
Proof. induction p;cbn [encode_certificate certificate_run];repeat first [assumption | apply pair_measured | apply atom_measured | apply term_measured | apply nat_measured | apply index_measured | apply step_measured | apply equality_measured]. Qed.
Corollary certificate_value n (p:Certificate n) : fst (certificate_run p)=encode_certificate p.
Proof. exact (proj1 (certificate_measured n p)). Qed.
Corollary certificate_work n (p:Certificate n) F : code_size (encode_certificate p)<=F ->
  snd (certificate_run p)<=field_budget F*code_size (encode_certificate p).
Proof. exact (proj2 (certificate_measured n p) F). Qed.

Fixpoint context_run {n} (c : ContextCode n) : code*nat :=
  match c with
  | EmptyContext => atom GEmpty
  | ExtendContext c r p => pair (atom GExtend)
      (pair (context_run c) (pair (nat_run r) (certificate_run p)))
  end.
Theorem context_measured n (p:ContextCode n) : measured (encode_context p) (context_run p).
Proof. induction p;cbn [encode_context context_run];repeat first [assumption | apply pair_measured | apply atom_measured | apply term_measured | apply nat_measured | apply index_measured | apply step_measured | apply equality_measured | apply certificate_measured]. Qed.
Corollary context_value n (p:ContextCode n) : fst (context_run p)=encode_context p.
Proof. exact (proj1 (context_measured n p)). Qed.
Corollary context_work n (p:ContextCode n) F : code_size (encode_context p)<=F ->
  snd (context_run p)<=field_budget F*code_size (encode_context p).
Proof. exact (proj2 (context_measured n p) F). Qed.
End CertificateSerializationExecution.
Print Assumptions CertificateSerializationExecution.step_measured.
Print Assumptions CertificateSerializationExecution.equality_measured.
Print Assumptions CertificateSerializationExecution.certificate_measured.
Print Assumptions CertificateSerializationExecution.context_measured.
