(** A fixed, syntax-computed tower stride pays the actual environment builder.
    Sampling uses the supplied tower's own digits, without a second table. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
  ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticMultiplicationLaws ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
  ArithmeticEnvironmentBuilderBounds ArithmeticTermTowerBounds.
Module ArithmeticIdentityCapacity.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
  ArithmeticEnvironmentBuilderBounds.ArithmeticEnvironmentBuilderBounds ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Definition stride:=height (limit (Var 0)).
Definition address i:=Mul (numeral stride) (Succ i).
Definition entry T b i B:=digitF T b (address i) B.
Lemma address_rename i f : rename_term f (address i)=address (rename_term f i).
Proof. unfold address;cbn [rename_term];rewrite numeral_rename;reflexivity. Qed.
Lemma address_subst i s : subst_term s (address i)=address (subst_term s i).
Proof. unfold address;cbn [subst_term];rewrite numeral_subst;reflexivity. Qed.
Lemma entry_rename T b i B f : rename_formula f (entry T b i B)=entry (rename_term f T) (rename_term f b) (rename_term f i) (rename_term f B).
Proof. unfold entry;rewrite bounded_digit_rename,address_rename;reflexivity. Qed.
Lemma entry_subst T b i B s : subst_formula s (entry T b i B)=entry (subst_term s T) (subst_term s b) (subst_term s i) (subst_term s B).
Proof. unfold entry;rewrite bounded_digit_subst,address_subst;reflexivity. Qed.
Lemma entry_bounded T b i B : bounded (entry T b i B).
Proof. apply digit_bounded. Qed.
Definition builder_bound G B : derives G (Le (limit B) (iterate stride B)).
Proof.
  pose proof (expression_bound (limit (Var 0)) G (fun _=>B) B (fun _=>reflexive G B)) as H.
  rewrite limit_subst in H;exact H.
Defined.
Definition initial_bound G B : derives G (Le (limit Zero) (iterate stride B)).
Proof.
  pose proof (expression_bound (limit (Var 0)) G (fun _=>Zero) B (fun _=>zero G B)) as H.
  rewrite limit_subst in H;exact H.
Defined.
Definition address_zero G : derives G (Eq (address Zero) (numeral stride)).
Proof. apply ArithmeticMultiplicationLaws.one_right. Defined.
Definition address_successor G i : derives G (Eq (address (Succ i)) (Add (address i) (numeral stride))).
Proof. apply arithmetic,multiplication_successor. Defined.
End ArithmeticIdentityCapacity.
Eval vm_compute in ArithmeticIdentityCapacity.stride.
Print Assumptions ArithmeticIdentityCapacity.builder_bound.
Print Assumptions ArithmeticIdentityCapacity.initial_bound.
