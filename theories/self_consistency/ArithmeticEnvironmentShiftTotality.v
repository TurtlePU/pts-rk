(** The two actual EnvScope clauses close bounded environment shift totality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticShiftEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentShiftSyntax ArithmeticEnvironmentShiftConstruction ArithmeticEnvironmentShiftWitnesses ArithmeticEnvironmentShiftSteps ArithmeticStrongInduction.
Module ArithmeticEnvironmentShiftTotality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentShiftSyntax.ArithmeticEnvironmentShiftSyntax ArithmeticEnvironmentShiftSteps.ArithmeticEnvironmentShiftSteps ArithmeticStrongInduction.ArithmeticStrongInduction.
Definition point_step G B W R V S T Z U E n k
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (MT:derives G (model Z S (Succ V) U (Succ Z)))
  (CS:derives G (Le (ArithmeticShiftEnvelopes.limit B) V))
  (CT:derives G (Le (limit B W) Z))
  (HP:derives G (before (property B W T Z U) E))
  (HF:derives G (fact T (Succ W) EnvScope [n;k;E])) : derives G (certificate B W Z U n k E).
Proof.
  assert (BK:derives G (Le k W)) by
    (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvScope) [n;k;E] 1 HF)).
  assert (BE:derives G (Le E W)) by
    (apply reflects;exact (ArithmeticCheckerFacts.field_bound G T (Succ W) (slot EnvScope) [n;k;E] 2 HF)).
  eapply cases;[|exact HM|exact HF].
  split;[exact (empty_step G B W R V S T Z U n k E MT CT BE)|].
  split;[exact (extension_step G B W R V S T Z U n k E MR MS MT CS CT HP BK BE)|exact tt].
Defined.
Definition at_step G B W R V S T Z U E
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (MT:derives G (model Z S (Succ V) U (Succ Z)))
  (CS:derives G (Le (ArithmeticShiftEnvelopes.limit B) V))
  (CT:derives G (Le (limit B W) Z))
  (HP:derives G (before (property B W T Z U) E)) : derives G (at_code B W T Z U E).
Proof.
  pose proof (push 2 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 2 W G _ MS) as PS;unfold raise in PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 2 W G _ CS) as PCS;unfold raise in PCS;cbn [rename_formula] in PCS;rewrite ArithmeticShiftEnvelopes.limit_rename in PCS.
  pose proof (push 2 W G _ CT) as PCT;unfold raise in PCT;cbn [rename_formula] in PCT;rewrite limit_rename in PCT.
  pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
  eapply point_step;[relax PR|relax PS|relax PM|relax PT|relax PCS|relax PCT|relax PP|apply here].
Defined.
Definition all_total G B W R V S T Z U
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (MT:derives G (model Z S (Succ V) U (Succ Z)))
  (CS:derives G (Le (ArithmeticShiftEnvelopes.limit B) V))
  (CT:derives G (Le (limit B W) Z)) : derives G (All (property B W T Z U)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S CS) as PCS;cbn [rename_formula] in PCS;rewrite ArithmeticShiftEnvelopes.limit_rename in PCS.
  pose proof (renaming _ _ Datatypes.S CT) as PCT;cbn [rename_formula] in PCT;rewrite limit_rename in PCT.
  apply all_intro,imp_intro;eapply at_step;
    [relax PR|relax PS|relax PM|relax PT|relax PCS|relax PCT|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B W T Z U)) end.
  apply here.
Defined.
Definition shift_total G B W R V S T Z U n k E
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MS:derives G (ArithmeticCheckerFacts.model V S (Succ V)))
  (HM:derives G (model W R (Succ B) T (Succ W)))
  (MT:derives G (model Z S (Succ V) U (Succ Z)))
  (CS:derives G (Le (ArithmeticShiftEnvelopes.limit B) V))
  (CT:derives G (Le (limit B W) Z))
  (HF:derives G (fact T (Succ W) EnvScope [n;k;E])) : derives G (certificate B W Z U n k E).
Proof.
  pose proof (all_elim G _ E (all_total G B W R V S T Z U MR MS HM MT CS CT)) as HP;rewrite property_inst in HP.
  exact (use_at G B W T Z U E n k HP HF).
Defined.
End ArithmeticEnvironmentShiftTotality.
Print Assumptions ArithmeticEnvironmentShiftTotality.all_total.
Print Assumptions ArithmeticEnvironmentShiftTotality.shift_total.
