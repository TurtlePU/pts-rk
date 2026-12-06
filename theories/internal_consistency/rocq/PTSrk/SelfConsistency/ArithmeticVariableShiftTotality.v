(** Complete length induction constructs actual EnvShift for consecutive
    variables, with one elementary carrier and both output bounds discharged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram
  ArithmeticVariableListBounds ArithmeticVariableShiftSyntax ArithmeticVariableShiftSteps.
Module ArithmeticVariableShiftTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticVariableListBounds.ArithmeticVariableListBounds
  ArithmeticVariableShiftSyntax.ArithmeticVariableShiftSyntax ArithmeticVariableShiftSteps.ArithmeticVariableShiftSteps.
Definition point_step G N W R T A i k E
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HI:derives G (Le (Add (Succ i) k) N))
  (HP:derives G (before (property N W T A) k))
  (HV:derives G (ArithmeticVariableEnvironmentProgram.fact A (Succ W) i E))
  (HS:derives G (fact T (Succ W) (slot EnvScope) [N;k;E])) : derives G (certificate N W T A i k E).
Proof.
  eapply ArithmeticHereditaryFacts.cases;[|exact MT|exact HS].
  split;[exact (empty_step G N W R T A i k E MT MA HC HI)|].
  split;[exact (node_step G N W R T A i k E MR MT MA HC HI HP HV)|exact tt].
Defined.
Definition at_step G N W R T A k
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HP:derives G (before (property N W T A) k)) : derives G (at_code N W T A k).
Proof.
  pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 2 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 2 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push 2 W G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PR|relax PT|relax PA|relax PC|apply here|relax PP|apply under,under,here|apply under,here].
Defined.
Definition all_shifts G N W R T A
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) : derives G (All (property N W T A)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro;eapply at_step;[relax PR|relax PT|relax PA|relax PC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property N W T A)) end.
  apply here.
Defined.
Definition shift_total G N W R T A i k E
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HI:derives G (Le (Add (Succ i) k) N))
  (HV:derives G (ArithmeticVariableEnvironmentProgram.fact A (Succ W) i E))
  (HS:derives G (fact T (Succ W) (slot EnvScope) [N;k;E])) : derives G (certificate N W T A i k E).
Proof.
  pose proof (all_elim G _ k (all_shifts G N W R T A MR MT MA HC)) as H;rewrite property_inst in H.
  exact (use_at G N W T A i k E H HV HS HI).
Defined.
End ArithmeticVariableShiftTotality.
Print Assumptions ArithmeticVariableShiftTotality.all_shifts.
Print Assumptions ArithmeticVariableShiftTotality.shift_total.
