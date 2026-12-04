(** An increment of a positive index increases its literal binary code by at least two.
    The strict gap absorbs the reversed low-bit tags on an odd carry. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
 ArithmeticCheckerInversion ArithmeticHornCases ArithmeticPositiveCases ArithmeticPositiveChildCodes
 ArithmeticEncodingFunctionSyntax ArithmeticPositiveInjectivity ArithmeticCallCongruence
 ArithmeticNumeralDeductions ArithmeticPositiveDigitView ArithmeticPairSquaring
 ArithmeticSuccessorCodeBounds ArithmeticPositiveSuccessorSteps ArithmeticNaturalSuccessorBound ArithmeticNaturalFunctionality ArithmeticPrefixRules ArithmeticDigitSubstitution ArithmeticAdditionOrder ArithmeticTreeCodes ArithmeticStructuralCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerInversion.ArithmeticCheckerInversion
 ArithmeticHornCases.ArithmeticHornCases ArithmeticPositiveCases.ArithmeticPositiveCases
 ArithmeticPositiveChildCodes.ArithmeticPositiveChildCodes ArithmeticCallCongruence.ArithmeticCallCongruence
 ArithmeticSuccessorCodeBounds.ArithmeticSuccessorCodeBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition gap a b:=Le (Succ (Succ a)) b.
Lemma two_apart G x y u v (sum:derives G (Le (Succ (Add x y)) (Add (Succ u) v))):
 derives G (gap (pair_term x y) (pair_term (Succ u) v)).
Proof.
 assert (same:derives G (Eq (Add u (Succ v)) (Add (Succ u) v))).
 { eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor]. }
 eapply right_equality with (t:=Succ (pair_term u (Succ v))).
 - unfold pair_term;eapply ArithmeticEquality.transitivity;[apply symmetry;apply arithmetic,addition_successor|].
   apply addition;[apply addition;[apply eq_reflexivity|apply multiplication;exact same]|apply eq_reflexivity].
 - apply successor_monotone,ArithmeticPairDeductions.ordered;eapply right_equality;[apply symmetry;exact same|exact sum].
Qed.
Lemma even_digit G a:derives G (gap (constructor false a) (constructor true a)).
Proof. apply two_apart;eapply right_equality;[apply symmetry,left_successor|apply reflexive]. Qed.
Lemma odd_digit G a b (g:derives G (gap a b)):derives G (gap (constructor true a) (constructor false b)).
Proof. apply two_apart.
 eapply left_equality with (s:=Add (atom PEven) (Succ (Succ a))).
 - eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor].
   eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor].
 - apply ArithmeticAdditionOrder.right_monotone,g.
Qed.
Lemma gap_bounded a b:bounded (gap a b). Proof. constructor. Qed.
Lemma gap_rename a b f:rename_formula f (gap a b)=gap (rename_term f a) (rename_term f b). Proof. reflexivity. Qed.
Lemma gap_subst a b f:subst_formula f (gap a b)=gap (subst_term f a) (subst_term f b). Proof. reflexivity. Qed.
Definition at_code W T a:=BAll W (BAll (shift_term W)
 (Imp (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) Positive
 [shift_term (shift_term a);Var 1])
 (Imp (fact (shift_term (shift_term T)) (Succ (shift_term (shift_term W))) Positive [Var 0;Succ (Var 1)])
 (gap (shift_term (shift_term a)) (Var 0))))).
Definition property W T:=at_code (shift_term W) (shift_term T) (Var 0).
Lemma at_bounded W T a : bounded (at_code W T a).
Proof. apply bounded_all,bounded_all,bounded_imp;[apply fact_bounded|].
 apply bounded_imp;[apply fact_bounded|apply gap_bounded]. Qed.
Lemma at_rename W T a f : rename_formula f (at_code W T a)=
 at_code (rename_term f W) (rename_term f T) (rename_term f a).
Proof. unfold at_code,BAll;cbn [rename_formula rename_term];rewrite !fact_rename,gap_rename,!rename_shift;
 cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma at_subst W T a s : subst_formula s (at_code W T a)=
 at_code (subst_term s W) (subst_term s T) (subst_term s a).
Proof. unfold at_code,BAll;cbn [subst_formula subst_term];rewrite !fact_subst,gap_subst,!lift_shift;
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
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) : derives G (gap a b).
Proof.
 pose proof (all_elim G _ n H) as H1.
 cbn [inst subst_formula subst_term replace_zero] in H1.
 repeat rewrite lift_shift in H1;repeat rewrite instantiate_shift_term in H1.
 pose proof (imp_elim _ _ _ H1 HN) as H2.
 pose proof (all_elim G _ b H2) as H3.
 cbn [inst subst_formula subst_term replace_zero] in H3.
 repeat (progress (rewrite ?fact_subst,?gap_subst,?lift_shift,?instantiate_shift_term in H3;
 cbn [map subst_term replace_zero lift_subst shift_term rename_term] in H3)).
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H3 HB) HF) HK).
Defined.
Definition prior G W T a x n b (H:derives G (before (property W T) a))
 (HX:derives G (Le (Succ x) a)) (HN:derives G (Le n W)) (HB:derives G (Le b W))
 (HF:derives G (fact T (Succ W) Positive [x;n]))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) : derives G (gap x b).
Proof. pose proof (use_row G _ a x H HX) as K;rewrite property_inst in K;
 exact (use_at G W T x n b K HN HB HF HK). Defined.
Definition odd_value G W T t a n b (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) t)) (HA:derives G (Le (Succ a) t))
 (HF:derives G (fact T (Succ W) Positive [a;n]))
 (HK:derives G (fact T (Succ W) Positive [b;value false (Succ n)])) :
 derives G (gap (constructor true a) b).
Proof.
 pose proof (ArithmeticPositiveDigitView.recover G false W T b (Succ n) HM (successor_monotone G Zero n (zero G n)) HK) as HV.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite before_rename,property_rename in PP.
 pose proof (renaming _ _ Datatypes.S HA) as PA;cbn [rename_formula rename_term] in PA.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 assert (HN:derives G (Le n W)) by (apply reflects;exact (field_bound G T (Succ W) Positive [a;n] 1 HF)).
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
 unfold ArithmeticPositiveDigitView.view,BEx in HV;eapply ex_elim;[exact HV|].
 unfold shift_formula;rewrite gap_rename,constructor_rename.
 eapply right_equality;[apply symmetry;eapply and_left;eapply and_right;apply here|].
 apply odd_digit.
 eapply prior;[relax PP|relax PA|relax PN|eapply and_left;apply here|relax PF|eapply and_right;eapply and_right;apply here].
Defined.
Definition one_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) :
 branch positive_one G W T (Succ W) (invoke Positive [a;n]) (gap a b).
Proof.
 unfold branch;rewrite raise_zero.
 match goal with |-derives ?C _=>pose proof (one_head C T (Succ W) a n (here _ _)) as HE end.
 match goal with |-derives ?C _=>assert (B:derives C (Eq b two_code)) end.
 { eapply ArithmeticPositiveSuccessorSteps.at_two;[apply under;exact HM|].
   eapply two_equal;[apply eq_reflexivity|apply successor,symmetry;eapply second_argument;exact HE|apply under;exact HK]. }
 eapply left_equality;[apply successor,successor;eapply first_argument;exact HE|].
 eapply right_equality;[apply symmetry;exact B|eapply transitive;[apply ArithmeticNumeralDeductions.order with (m:=32) (n:=3);lia|apply ArithmeticPairDeductions.tag_bound]].
Defined.
Definition even_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) :
 branch positive_even G W T (Succ W) (invoke Positive [a;n]) (gap a b).
Proof.
 change (branch (digit_clause false) G W T (Succ W) (invoke Positive [a;n]) (gap a b)).
 unfold branch;rewrite locals;unfold raise;rewrite gap_rename.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map rename_term] in PK.
 match goal with |-derives ?C _=>
 pose proof (digit_head C false T (Succ W) a n (here _ _)) as HE;
 pose proof (digit_fact C false T (Succ W) (invoke Positive [a;n]) (here _ _)) as HF;
 assert (HV:derives C (fact (up 2 T) (Succ (up 2 W)) Positive [up 2 b;value true (Var 1)])) end.
 { eapply two_equal;[apply eq_reflexivity|apply successor,symmetry;eapply second_argument;exact HE|apply under;exact PK]. }
 match goal with |-derives ?C _=>
 pose proof (all_elim C _ (Var 0) (ArithmeticPositiveInjectivity.all_injective C (up 2 W) (up 2 T) (Succ (up 2 W)) (under _ _ _ PM))) as HU end.
 rewrite ArithmeticEncodingFunctionSyntax.property_inst in HU.
 match goal with |-derives ?C _=>assert (HB:derives C (Eq (up 2 b) (constructor true (Var 0)))) end.
 { eapply (constructor_code _ true (up 2 W) (up 2 T) (Succ (up 2 W)) (Var 0) (Var 1) (up 2 b));
   [apply under;exact PM|exact HU|apply under;exact (variable_bound 2 W G 1 ltac:(lia))|exact HF|exact HV]. }
 eapply right_equality;[apply symmetry;exact HB|].
 eapply left_equality;[apply successor,successor;eapply first_argument;exact HE|apply even_digit].
Defined.
Definition odd_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) a))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) :
 branch positive_odd G W T (Succ W) (invoke Positive [a;n]) (gap a b).
Proof.
 change (branch (digit_clause true) G W T (Succ W) (invoke Positive [a;n]) (gap a b)).
 unfold branch;rewrite locals;unfold raise;rewrite gap_rename.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map rename_term] in PK.
 match goal with |-derives ?C _=>
 pose proof (digit_head C true T (Succ W) a n (here _ _)) as HE;
 pose proof (digit_fact C true T (Succ W) (invoke Positive [a;n]) (here _ _)) as HF;
 assert (HV:derives C (fact (up 2 T) (Succ (up 2 W)) Positive [up 2 b;value false (Succ (Var 1))])) end.
 { eapply two_equal;[apply eq_reflexivity| |apply under;exact PK].
   eapply ArithmeticEquality.transitivity;[apply successor,symmetry;eapply second_argument;exact HE|apply symmetry,double_successor]. }
 eapply left_equality;[apply successor,successor;eapply first_argument;exact HE|].
 eapply odd_value;[apply under;exact PM|apply under;exact PP| |exact HF|exact HV].
 eapply right_equality;[eapply first_argument;exact HE|apply ArithmeticPairDeductions.right_bound].
Defined.
Definition point_step G W T a n b (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) a))
 (HF:derives G (fact T (Succ W) Positive [a;n]))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) : derives G (gap a b).
Proof.
 eapply checker;[|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [positive_one;positive_even;positive_odd] G W T (Succ W)
 (invoke Positive [a;n]) (gap a b)).
 split;[exact (one_step G W T a n b HM HK)|].
 split;[exact (even_step G W T a n b HM HK)|].
 split;[exact (odd_step G W T a n b HM HP HK)|exact tt].
Defined.
Definition at_step G W T a (HM:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T) a)) : derives G (at_code W T a).
Proof.
 pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold at_code;rewrite !ArithmeticPositiveInjectivity.twice.
 apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_successors G W T (HM:derives G (model W T (Succ W))) : derives G (All (property W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 apply all_intro,imp_intro;apply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end;apply here.
Defined.
Definition bound G W T a n b (HM:derives G (model W T (Succ W)))
 (HF:derives G (fact T (Succ W) Positive [a;n]))
 (HK:derives G (fact T (Succ W) Positive [b;Succ n])) : derives G (gap a b).
Proof.
 pose proof (all_elim G _ a (all_successors G W T HM)) as H;rewrite property_inst in H.
 eapply use_at;[exact H| | |exact HF|exact HK].
 - apply reflects;exact (field_bound G T (Succ W) Positive [a;n] 1 HF).
 - apply reflects;exact (field_bound G T (Succ W) Positive [b;Succ n] 0 HK).
Defined.

Theorem natural G W T a i b (M:derives G (model W T (Succ W)))
 (A:derives G (fact T (Succ W) Natural [a;i])) (B:derives G (fact T (Succ W) Natural [b;Succ i])):derives G (Le a b).
Proof.
 eapply or_elim;[exact (ArithmeticNaturalFunctionality.natural_view _ _ _ _ _ _ M A)| |].
 - eapply left_equality;[apply symmetry;eapply and_left,here|apply zero].
 - do 2 apply ArithmeticCallBounds.forget_successor;eapply bound;[apply under;exact M|apply here|apply under;eapply ArithmeticNaturalSuccessorBound.positive_successor;eassumption].
Qed.
Print Assumptions natural.
