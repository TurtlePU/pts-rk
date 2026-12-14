(** Every accepted trace yields the literal ORIGINAL readback in one fixed
    enlarged original model. Bounded induction traverses the certificate;
    its term, annotations, certificate and target are preserved exactly. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax ArithmeticReadbackTraceProgram
 ArithmeticReadbackTraceErasureSyntax ArithmeticReadbackTraceErasureBounds ArithmeticReadbackTraceErasureSteps.
Module ArithmeticReadbackTraceErasure.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax
 ArithmeticReadbackTraceErasureSyntax.ArithmeticReadbackTraceErasureSyntax
 ArithmeticReadbackTraceErasureBounds.ArithmeticReadbackTraceErasureBounds ArithmeticReadbackTraceErasureSteps.ArithmeticReadbackTraceErasureSteps.
Definition point_step G normal V W N R m T H U e k t d v
 (MT:derives G (model N R m T (Succ N))) (MU:derives G (model W R m U (Succ W)))
 (MH:derives G (ArithmeticReadbackTraceProgram.model V T (Succ N) H))
 (HN:derives G (Le N W)) (HC:derives G (Le (limit V) W))
 (HP:derives G (before (property V W H U) d))
 (HF:derives G (ArithmeticReadbackTraceProgram.fact V H normal e k t d v)) :
 derives G (fact U (Succ W) (op normal) [k;t;d;v]).
Proof.
 pose proof (actual_head G normal V W H e k t d v HC HF) as HB.
 destruct normal.
 - eapply ArithmeticReadbackTraceProgram.cases;[|exact MH|exact HF].
   split;[exact (atomic_step G V W N R m T H U e k t d v MU HP HB)|].
   split;[exact (node_step G LamNode V W N R m T H U e k t d v MU HP HB)|].
   split;[exact (expansion_step G V W N R m T H U e k t d v MT MU HN HP HB)|exact tt].
 - eapply ArithmeticReadbackTraceProgram.cases;[|exact MH|exact HF].
   split;[exact (leaf_step G false V W N R m T H U e k t d v MT MU HN)|].
   split;[exact (leaf_step G true V W N R m T H U e k t d v MT MU HN)|].
   split;[exact (node_step G PiNode V W N R m T H U e k t d v MU HP HB)|].
   split;[exact (node_step G AppNode V W N R m T H U e k t d v MU HP HB)|exact tt].
Defined.
Definition at_step G normal V W N R m T H U d
 (MT:derives G (model N R m T (Succ N))) (MU:derives G (model W R m U (Succ W)))
 (MH:derives G (ArithmeticReadbackTraceProgram.model V T (Succ N) H))
 (HN:derives G (Le N W)) (HC:derives G (Le (limit V) W))
 (HP:derives G (before (property V W H U) d)) : derives G (one_at normal V W H U d).
Proof.
 pose proof (push 4 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 4 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
 pose proof (push 4 V G _ MH) as PM;unfold raise in PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (push 4 V G _ HN) as PN;unfold raise in PN;cbn [rename_formula] in PN.
 pose proof (push 4 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply (point_step _ normal);[relax PT|relax PU|relax PM|relax PN|relax PC|relax PP|apply here].
Defined.
Definition all_erased G V W N R m T H U
 (MT:derives G (model N R m T (Succ N))) (MU:derives G (model W R m U (Succ W)))
 (MH:derives G (ArithmeticReadbackTraceProgram.model V T (Succ N) H))
 (HN:derives G (Le N W)) (HC:derives G (Le (limit V) W)) : derives G (All (property V W H U)).
Proof.
 apply course_of_values;[apply both_bounded|].
 pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ S MH) as PM;rewrite ArithmeticReadbackTraceProgram.model_rename in PM.
 pose proof (renaming _ _ S HN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 apply all_intro,imp_intro.
 match goal with |-derives ?C _=>
 assert (HP:derives C (before (property (shift_term V) (shift_term W) (shift_term H) (shift_term U)) (Var 0)))
 by (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V W H U));apply here) end.
 apply and_intro;eapply at_step;
 [apply under;exact PT|apply under;exact PU|apply under;exact PM|apply under;exact PN|apply under;exact PC|exact HP|
  apply under;exact PT|apply under;exact PU|apply under;exact PM|apply under;exact PN|apply under;exact PC|exact HP].
Defined.
Definition readback G normal V W N R m T H U e k t d v
 (MT:derives G (model N R m T (Succ N))) (MU:derives G (model W R m U (Succ W)))
 (MH:derives G (ArithmeticReadbackTraceProgram.model V T (Succ N) H))
 (HN:derives G (Le N W)) (HC:derives G (Le (limit V) W))
 (HF:derives G (ArithmeticReadbackTraceProgram.fact V H normal e k t d v)) :
 derives G (fact U (Succ W) (op normal) [k;t;d;v]).
Proof.
 pose proof (all_elim G _ d (all_erased G V W N R m T H U MT MU MH HN HC)) as HA;rewrite property_inst in HA.
 eapply (use_one _ normal);[|exact HF].
 destruct normal;[eapply and_left|eapply and_right];exact HA.
Defined.
End ArithmeticReadbackTraceErasure.
Print Assumptions ArithmeticReadbackTraceErasure.all_erased.
Print Assumptions ArithmeticReadbackTraceErasure.readback.
