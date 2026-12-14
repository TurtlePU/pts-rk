(** Complete bounded source-list induction discharges consecutive-variable shift preservation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds
  ArithmeticVariableEnvironmentShiftSyntax ArithmeticVariableEnvironmentShiftSteps.
Module ArithmeticVariableEnvironmentShift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticVariableEnvironmentBounds.ArithmeticVariableEnvironmentBounds ArithmeticVariableEnvironmentShiftSyntax.ArithmeticVariableEnvironmentShiftSyntax ArithmeticVariableEnvironmentShiftSteps.ArithmeticVariableEnvironmentShiftSteps.
Definition point_step G B W L R A T i E F
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HC:derives G (cover B W L)) (BI:derives G (Le i (Succ B)))
  (HP:derives G (before (property B W L A T) E))
  (HN:derives G (fact A (Succ L) Context [i;E])) (HS:derives G (fact T (Succ W) (slot EnvShift) [E;F])) :
  derives G (fact A (Succ L) Context [Succ i;F]).
Proof.
  pose proof (reflects G _ _ (field_bound G T (Succ W) (slot EnvShift) [E;F] 1 HS)) as BF.
  eapply ArithmeticHereditaryFacts.cases;[|exact MT|exact HS].
  split;[exact (empty_step G B W L R A T i E F MA HC BI BF)|].
  split;[exact (node_step G B W L R A T i E F MR MA HC BF HP HN)|exact tt].
Defined.
Definition index_step G B W L R A T i E
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HC:derives G (cover B W L)) (BI:derives G (Le i (Succ B)))
  (HP:derives G (before (property B W L A T) E)) : derives G (at_index W L A T i E).
Proof.
  pose proof (push 1 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 1 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push 1 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 1 W G _ HC) as PC;unfold raise in PC;rewrite cover_rename in PC.
  pose proof (push 1 W G _ BI) as PI;unfold raise in PI;cbn [rename_formula] in PI.
  pose proof (push 1 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  unfold at_index,point;apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply point_step;[relax PR|relax PA|relax PT|relax PC|relax PI|relax PP|apply under,here|apply here].
Defined.
Definition at_step G B W L R A T E
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HC:derives G (cover B W L)) (HP:derives G (before (property B W L A T) E)) : derives G (at_code B W L A T E).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S HC) as PC;rewrite cover_rename in PC.
  pose proof (renaming _ _ S HP) as PP;rewrite before_rename,property_rename in PP.
  unfold at_code;apply all_intro,imp_intro;eapply index_step;[apply under;exact PR|apply under;exact PA|apply under;exact PT|apply under;exact PC|apply here|apply under;exact PP].
Defined.
Definition all_preserved G B W L R A T
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HC:derives G (cover B W L)) : derives G (All (property B W L A T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S HC) as PC;rewrite cover_rename in PC.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PR|apply under;exact PA|apply under;exact PT|apply under;exact PC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property B W L A T)) end.
  apply here.
Defined.
Definition shift_variables G B W L R A T i E F
  (MR:derives G (model B R (Succ B)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HC:derives G (cover B W L)) (BI:derives G (Le i (Succ B)))
  (HN:derives G (fact A (Succ L) Context [i;E])) (HS:derives G (fact T (Succ W) (slot EnvShift) [E;F])) :
  derives G (fact A (Succ L) Context [Succ i;F]).
Proof.
  pose proof (all_elim G _ E (all_preserved G B W L R A T MR MA MT HC)) as H;rewrite property_inst in H.
  exact (use_at G B W L A T i E F H BI HN HS).
Defined.
End ArithmeticVariableEnvironmentShift.
Print Assumptions ArithmeticVariableEnvironmentShift.all_preserved.
Print Assumptions ArithmeticVariableEnvironmentShift.shift_variables.
