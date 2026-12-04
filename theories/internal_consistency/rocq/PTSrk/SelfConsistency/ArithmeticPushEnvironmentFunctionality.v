(** Complete bounded cutoff induction proves Push functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticOrderDifference
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryFacts
  ArithmeticPushFunctionSyntax ArithmeticPushEnvironmentValues.
Module ArithmeticPushEnvironmentFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticPushFunctionSyntax.ArithmeticPushFunctionSyntax ArithmeticPushEnvironmentValues.ArithmeticPushEnvironmentValues.
Lemma twice t : shift_term (shift_term t)=up 2 t.
Proof. unfold shift_term,up;rewrite rename_term_comp;reflexivity. Qed.
Definition cutoff_equal G W T m j n u E (HQ:derives G (Eq m j))
  (HE:derives G (fact T (Succ W) Push [m;n;u;E])) : derives G (fact T (Succ W) Push [j;n;u;E]).
Proof. eapply transport;[|exact HE];split;[exact HQ|repeat split;try apply eq_reflexivity;exact tt]. Defined.
Definition positive_step G B W R T m n u E F
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HP:derives G (before (property W T n u) m)) (HN:derives G (Le (Succ Zero) m))
  (HE:derives G (fact T (Succ W) Push [m;n;u;E]))
  (HF:derives G (fact T (Succ W) Push [m;n;u;F])) : derives G (Eq E F).
Proof.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite before_rename,property_rename in PP.
  pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite fact_rename in PE;cbn [map] in PE.
  pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
  eapply ex_elim;[exact (ArithmeticOrderDifference.total G (Succ Zero) m HN)|].
  unfold shift_formula;cbn [rename_formula].
  match goal with |-derives ?C _=>assert (EQ:derives C (Eq (shift_term m) (Succ (Var 0)))) by
    (eapply transitivity;[eapply and_right;apply here|];
     eapply transitivity;[apply left_successor|apply successor,ArithmeticAdditionOrder.left_zero]) end.
  eapply successor_equal;[apply under;exact PR|apply under;exact PM| | |].
  - eapply prior_value;[apply under;exact PP|eapply right_equality;[apply symmetry;exact EQ|apply reflexive]].
  - eapply cutoff_equal;[exact EQ|apply under;exact PE].
  - eapply cutoff_equal;[exact EQ|apply under;exact PF].
Defined.
Definition point_step G B W R T m n u E F
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HP:derives G (before (property W T n u) m))
  (HE:derives G (fact T (Succ W) Push [m;n;u;E]))
  (HF:derives G (fact T (Succ W) Push [m;n;u;F])) : derives G (Eq E F).
Proof.
  eapply or_elim;[exact (discrete G Zero m (zero G m))| |].
  - eapply base_equal;[apply under;exact MR|apply under;exact HM| |].
    + eapply cutoff_equal;[apply symmetry,here|apply under;exact HE].
    + eapply cutoff_equal;[apply symmetry,here|apply under;exact HF].
  - eapply positive_step;[apply under;exact MR|apply under;exact HM|apply under;exact HP|apply here|
      apply under;exact HE|apply under;exact HF].
Defined.
Definition at_step G B W R T m n u
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HP:derives G (before (property W T n u) m)) : derives G (unique W T n u m).
Proof.
  pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold unique;rewrite !twice.
  apply all_intro,imp_intro,all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PR|relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_unique G B W R T n u
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W))) : derives G (All (property W T n u)).
Proof.
  apply course_of_values;[apply unique_bounded|].
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PR|apply under;exact PM|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T n u)) end.
  apply here.
Defined.
Definition push_unique G B W R T m n u E F
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (HE:derives G (fact T (Succ W) Push [m;n;u;E]))
  (HF:derives G (fact T (Succ W) Push [m;n;u;F])) : derives G (Eq E F).
Proof.
  pose proof (all_elim G _ m (all_unique G B W R T n u MR HM)) as HU;rewrite property_inst in HU.
  exact (apply_unique G W T n u m E F HU HE HF).
Defined.
End ArithmeticPushEnvironmentFunctionality.
Print Assumptions ArithmeticPushEnvironmentFunctionality.all_unique.
Print Assumptions ArithmeticPushEnvironmentFunctionality.push_unique.
