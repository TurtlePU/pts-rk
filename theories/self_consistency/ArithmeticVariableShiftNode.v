(** Invert an actual consecutive entry and apply the shorter shift construction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentViews
  ArithmeticHereditaryFacts ArithmeticVariableListBounds ArithmeticVariableListConstruction ArithmeticVariableShiftSyntax ArithmeticVariableShiftConstruction.
Module ArithmeticVariableShiftNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticVariableListBounds.ArithmeticVariableListBounds
  ArithmeticVariableShiftSyntax.ArithmeticVariableShiftSyntax.
Definition node_result G N W R T A i k E u
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Add (Succ i) (Succ k)) N))
  (HP:derives G (at_code N W T A k))
  (HV:derives G (ArithmeticVariableEnvironmentProgram.fact A (Succ W) i (binary GExtend E u)))
  (HS:derives G (fact T (Succ W) Maximum [N;k;E])) :
  derives G (certificate N W T A i (Succ k) (binary GExtend E u)).
Proof.
  pose proof (push 1 W G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 1 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (push 1 W G _ MA) as PA;unfold raise in PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (push 1 W G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 1 W G _ HK) as PK;unfold raise in PK;cbn [rename_formula rename_term] in PK.
  pose proof (push 1 W G _ HP) as PP;unfold raise in PP;rewrite at_rename in PP.
  pose proof (push 1 W G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map] in PS.
  pose proof (ArithmeticVariableEnvironmentViews.extension_view G W R (Succ W) A (Succ W) i E u MA HV) as Hview.
  unfold ArithmeticVariableEnvironmentViews.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
  unfold raise;rewrite certificate_rename;unfold up;rewrite binary_rename;cbn [rename_term].
  eapply source_equal;[apply binary_equal;[apply eq_reflexivity|apply symmetry;eapply and_left;apply here]|].
  eapply ArithmeticVariableShiftConstruction.from_tail;[relax PR|relax PT|relax PA|relax PC|relax PK|eapply and_right;eapply and_right;apply here|].
  eapply use_at;[relax PP|eapply and_left;eapply and_right;apply here|relax PS|].
  eapply ArithmeticVariableListConstruction.tail_interval;relax PK.
Defined.
End ArithmeticVariableShiftNode.
Print Assumptions ArithmeticVariableShiftNode.node_result.
