(** Bounded substitution functionality, quantified over both cutoff and
    replacement. This is the induction property for the literal input code. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax
  ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticSubstitutionFunctionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition unique W T n k v x:=BAll W (BAll (shift_term W)
  (Imp (fact (shift_term (shift_term T)) (shift_term (shift_term n)) Substitute
    [shift_term (shift_term k);shift_term (shift_term v);shift_term (shift_term x);Var 1])
    (Imp (fact (shift_term (shift_term T)) (shift_term (shift_term n)) Substitute
      [shift_term (shift_term k);shift_term (shift_term v);shift_term (shift_term x);Var 0]) (Eq (Var 1) (Var 0))))).
Definition at_cutoff W T n k x:=BAll W
  (unique (shift_term W) (shift_term T) (shift_term n) (shift_term k) (Var 0) (shift_term x)).
Definition at_code W T n x:=BAll W (at_cutoff (shift_term W) (shift_term T) (shift_term n) (Var 0) (shift_term x)).
Definition property W T n:=at_code (shift_term W) (shift_term T) (shift_term n) (Var 0).
Lemma unique_bounded W T n k v x : bounded (unique W T n k v x).
Proof. apply bounded_all,bounded_all,bounded_imp;[apply fact_bounded|].
  apply bounded_imp;[apply fact_bounded|constructor]. Qed.
Lemma at_bounded W T n x : bounded (at_code W T n x).
Proof. apply bounded_all,bounded_all,unique_bounded. Qed.
Lemma unique_rename W T n k v x f : rename_formula f (unique W T n k v x)=
  unique (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f v) (rename_term f x).
Proof. unfold unique,BAll;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma unique_subst W T n k v x s : subst_formula s (unique W T n k v x)=
  unique (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s v) (subst_term s x).
Proof. unfold unique,BAll;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma cutoff_rename W T n k x f : rename_formula f (at_cutoff W T n k x)=
  at_cutoff (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f x).
Proof. unfold at_cutoff,BAll;cbn [rename_formula rename_term];rewrite unique_rename,!rename_shift;reflexivity. Qed.
Lemma cutoff_subst W T n k x s : subst_formula s (at_cutoff W T n k x)=
  at_cutoff (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s x).
Proof. unfold at_cutoff,BAll;cbn [subst_formula subst_term];rewrite unique_subst,!lift_shift;reflexivity. Qed.
Lemma at_rename W T n x f : rename_formula f (at_code W T n x)=
  at_code (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f x).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite cutoff_rename,!rename_shift;reflexivity. Qed.
Lemma at_subst W T n x s : subst_formula s (at_code W T n x)=
  at_code (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s x).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite cutoff_subst,!lift_shift;reflexivity. Qed.
Lemma property_inst W T n x : inst x (property W T n)=at_code W T n x.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T n f : rename_formula (lift_rename f) (property W T n)=
  property (rename_term f W) (rename_term f T) (rename_term f n).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T n : past (property W T n)=
  before (property (shift_term W) (shift_term T) (shift_term n)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition apply_unique G W T n k v x y z (H:derives G (unique W T n k v x))
  (HY:derives G (Le y W)) (HZ:derives G (Le z W))
  (HF:derives G (fact T n Substitute [k;v;x;y])) (HK:derives G (fact T n Substitute [k;v;x;z])) : derives G (Eq y z).
Proof.
  pose proof (all_elim G _ y H) as H1.
  cbn [inst subst_formula subst_term replace_zero] in H1.
  repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
  pose proof (imp_elim _ _ _ H1 HY) as H2.
  pose proof (all_elim G _ z H2) as H3.
  cbn [inst subst_formula subst_term replace_zero] in H3.
  repeat (progress (rewrite ?fact_subst,?lift_shift,?instantiate_shift_term in H3;
    cbn [map subst_term replace_zero lift_subst shift_term rename_term] in H3)).
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H3 HZ) HF) HK).
Defined.
Definition apply_cutoff G W T n k v x (H:derives G (at_cutoff W T n k x)) (HV:derives G (Le v W)) :
  derives G (unique W T n k v x).
Proof. pose proof (all_elim G _ v H) as D.
  cbn [inst subst_formula subst_term replace_zero] in D.
  rewrite unique_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D.
  exact (imp_elim _ _ _ D HV).
Defined.
Definition apply_at G W T n k x (H:derives G (at_code W T n x)) (HK:derives G (Le k W)) : derives G (at_cutoff W T n k x).
Proof. pose proof (all_elim G _ k H) as D.
  cbn [inst subst_formula subst_term replace_zero] in D.
  rewrite cutoff_subst,!instantiate_shift_term in D;cbn [subst_term replace_zero] in D.
  exact (imp_elim _ _ _ D HK).
Defined.
Definition prior_value G W T n x a (HP:derives G (before (property W T n) x))
  (HA:derives G (Le (Succ a) x)) : derives G (at_code W T n a).
Proof. pose proof (use_row G _ x a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition at_unique G W T a k v u z (HU:derives G (at_code W T (Succ W) a))
  (HF:derives G (fact T (Succ W) Substitute [k;v;a;u]))
  (HK:derives G (fact T (Succ W) Substitute [k;v;a;z])) : derives G (Eq u z).
Proof.
  eapply apply_unique.
  - eapply apply_cutoff.
    + eapply apply_at;[exact HU|apply reflects;exact (field_bound G T (Succ W) Substitute [k;v;a;u] 0 HF)].
    + apply reflects;exact (field_bound G T (Succ W) Substitute [k;v;a;u] 1 HF).
  - apply reflects;exact (field_bound G T (Succ W) Substitute [k;v;a;u] 3 HF).
  - apply reflects;exact (field_bound G T (Succ W) Substitute [k;v;a;z] 3 HK).
  - exact HF.
  - exact HK.
Defined.
End ArithmeticSubstitutionFunctionSyntax.
Print Assumptions ArithmeticSubstitutionFunctionSyntax.apply_unique.
Print Assumptions ArithmeticSubstitutionFunctionSyntax.apply_cutoff.
Print Assumptions ArithmeticSubstitutionFunctionSyntax.apply_at.
Print Assumptions ArithmeticSubstitutionFunctionSyntax.at_unique.
