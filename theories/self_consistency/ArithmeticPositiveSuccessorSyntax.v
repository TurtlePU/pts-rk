(** Bounded induction predicate for consecutive original Positive codes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax
 ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSuccessorCodeBounds.
Module ArithmeticPositiveSuccessorSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSuccessorCodeBounds.ArithmeticSuccessorCodeBounds.
Definition at_code W T a:=BAll W (BAll (shift_term W)
 (Imp (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) Positive
 [shift_term (shift_term a);Var 1])
 (Imp (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) Positive [Var 0;Succ (Var 1)])
 (result (shift_term (shift_term a)) (Var 0))))).
Definition property W T:=at_code (shift_term W) (shift_term T) (Var 0).
Lemma at_bounded W T a : bounded (at_code W T a).
Proof. apply bounded_all,bounded_all,bounded_imp;[apply fact_bounded|].
 apply bounded_imp;[apply fact_bounded|apply result_bounded]. Qed.
Lemma at_rename W T a f : rename_formula f (at_code W T a)=
 at_code (rename_term f W) (rename_term f T) (rename_term f a).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite !fact_rename,result_rename,!rename_shift;
 cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma at_subst W T a s : subst_formula s (at_code W T a)=
 at_code (subst_term s W) (subst_term s T) (subst_term s a).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite !fact_subst,result_subst,!lift_shift;
 cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Lemma property_inst W T a : inst a (property W T)=at_code W T a.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename W T f : rename_formula (lift_rename f) (property W T)=
 property (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property W T : past (property W T)=before (property (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G W T a n b (H:derives G (at_code W T a))
 (HN:derives G (Le n W)) (HB:derives G (Le b W))
 (HF:derives G (fact T (Succ W) Positive [a;n]))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) : derives G (result a b).
Proof.
 pose proof (all_elim G _ n H) as H1.
 cbn [inst subst_formula subst_term replace_zero] in H1.
 repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
 pose proof (imp_elim _ _ _ H1 HN) as H2.
 pose proof (all_elim G _ b H2) as H3.
 cbn [inst subst_formula subst_term replace_zero] in H3.
 repeat (progress (rewrite ?fact_subst,?result_subst,?lift_shift,?instantiate_shift_term in H3;
 cbn [map subst_term replace_zero lift_subst shift_term rename_term] in H3)).
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H3 HB) HF) HK).
Defined.
Definition prior G W T a x n b (H:derives G (before (property W T) a))
 (HX:derives G (Le (Succ x) a)) (HN:derives G (Le n W)) (HB:derives G (Le b W))
 (HF:derives G (fact T (Succ W) Positive [x;n]))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) : derives G (result x b).
Proof. pose proof (use_row G _ a x H HX) as K;rewrite property_inst in K;
 exact (use_at G W T x n b K HN HB HF HK). Defined.
End ArithmeticPositiveSuccessorSyntax.
Print Assumptions ArithmeticPositiveSuccessorSyntax.use_at.
