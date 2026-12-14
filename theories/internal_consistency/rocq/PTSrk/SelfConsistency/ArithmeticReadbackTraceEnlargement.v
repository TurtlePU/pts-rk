(** Increasing the uniform intermediate envelope preserves the SAME literal
    readback trace. All recursive calls use one fixed target finite model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds ArithmeticReadbackTraceCarrier
 ArithmeticReadbackTraceEnlargementSyntax ArithmeticReadbackTraceEnlargementBounds ArithmeticReadbackTraceEnlargementSteps.
Module ArithmeticReadbackTraceEnlargement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticReadbackTraceProgram.ArithmeticReadbackTraceProgram
 ArithmeticReadbackTraceCarrier.ArithmeticReadbackTraceCarrier ArithmeticReadbackTraceBounds.ArithmeticReadbackTraceBounds
 ArithmeticReadbackTraceEnlargementSyntax.ArithmeticReadbackTraceEnlargementSyntax
 ArithmeticReadbackTraceEnlargementBounds.ArithmeticReadbackTraceEnlargementBounds ArithmeticReadbackTraceEnlargementSteps.ArithmeticReadbackTraceEnlargementSteps.
Definition point_step G normal V W T m H U D e b k t d v
 (MH:derives G (model V T m H)) (MU:derives G (model W T m U))
 (HC:derives G (Le (limit D b) W)) (HP:derives G (before (property V W H U D b) d))
 (HD:derives G (Le d D)) (HE:derives G (Le e b)) (HF:derives G (fact V H normal e k t d v)) : derives G (fact W U normal b k t d v).
Proof.
 pose proof (root_enlarge G e b k t v HE (root_bounds G normal V T m H e k t d v MH HF)) as BG.
 pose proof (head_bound G normal D W b k t d v HC HD BG) as HB.
 destruct normal.
 - eapply cases;[|exact MH|exact HF].
   split;[exact (atomic_step G V W T m H U D e b k t d v MU HD HE HP HB)|].
   split;[exact (node_step G LamNode V W T m H U D e b k t d v BG MU HD HE HP HB)|].
   split;[exact (expansion_step G V W T m H U D e b k t d v BG MU HD HE HP HB)|exact tt].
 - eapply cases;[|exact MH|exact HF].
   split;[exact (leaf_step G false V W T m H U e b k t d v BG MU HB)|].
   split;[exact (leaf_step G true V W T m H U e b k t d v BG MU HB)|].
   split;[exact (node_step G PiNode V W T m H U D e b k t d v BG MU HD HE HP HB)|].
   split;[exact (node_step G AppNode V W T m H U D e b k t d v BG MU HD HE HP HB)|exact tt].
Defined.
Definition at_step G normal V W T m H U D b d
 (MH:derives G (model V T m H)) (MU:derives G (model W T m U))
 (HC:derives G (Le (limit D b) W)) (HP:derives G (before (property V W H U D b) d)) : derives G (one_at normal V W H U D b d).
Proof.
 pose proof (push 4 V G _ MH) as PH;unfold raise in PH;rewrite model_rename in PH.
 pose proof (push 4 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
 pose proof (push 4 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro.
 eapply (point_step _ normal);[relax PH|relax PU|relax PC|relax PP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_enlarged G V W T m H U D b
 (MH:derives G (model V T m H)) (MU:derives G (model W T m U))
 (HC:derives G (Le (limit D b) W)) : derives G (All (property V W H U D b)).
Proof.
 apply course_of_values;[apply both_bounded|].
 pose proof (renaming _ _ S MH) as PH;rewrite model_rename in PH.
 pose proof (renaming _ _ S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 apply all_intro,imp_intro.
 match goal with |-derives ?C _=>
 assert (HP:derives C (before (property (shift_term V) (shift_term W) (shift_term H) (shift_term U) (shift_term D) (shift_term b)) (Var 0)))
 by (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V W H U D b));apply here) end.
 apply and_intro;eapply at_step;
 [apply under;exact PH|apply under;exact PU|apply under;exact PC|exact HP|
  apply under;exact PH|apply under;exact PU|apply under;exact PC|exact HP].
Defined.
Definition enlarge_trace G normal V W T m H U D e b k t d v
 (MH:derives G (model V T m H)) (MU:derives G (model W T m U))
 (HC:derives G (Le (limit D b) W)) (HD:derives G (Le d D)) (HE:derives G (Le e b))
 (HF:derives G (fact V H normal e k t d v)) : derives G (fact W U normal b k t d v).
Proof.
 pose proof (all_elim G _ d (all_enlarged G V W T m H U D b MH MU HC)) as HA;rewrite property_inst in HA.
 eapply (use_one _ normal);[|exact HD|exact HE|exact HF].
 destruct normal;[eapply and_left|eapply and_right];exact HA.
Defined.
End ArithmeticReadbackTraceEnlargement.
Print Assumptions ArithmeticReadbackTraceEnlargement.all_enlarged.
Print Assumptions ArithmeticReadbackTraceEnlargement.enlarge_trace.
