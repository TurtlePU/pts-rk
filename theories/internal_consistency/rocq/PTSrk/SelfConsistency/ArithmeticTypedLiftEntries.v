(** Binder lifting constructs both parts of the original typed entry:
    a replacement with target typing, and the conditional old-rank classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedLiftReplacement ArithmeticTypedClassRecovery ArithmeticTypedShiftLambda.
Module ArithmeticTypedLiftEntries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition classifier G P S J W T r k C A F B u z
 (MP:derives G (conditions P))
 (MS:derives G (ArithmeticTypingShiftSetup.conditions S))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (MJ:derives G (conditions J))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound S) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound S) (normal_bound J)))
 (MW:derives G (ArithmeticCheckerFacts.model W T (Succ W)))
 (HI:derives G (ArithmeticContextInsertionSyntax.insertion
  (ArithmeticTypingShiftSetup.insert_table S) (Succ (ArithmeticTypingShiftSetup.context_bound S)) k C Zero F))
 (HA:derives G (fact (syntax_table J) (Succ (syntax_bound J)) Shift [Zero;A;B]))
 (HU:derives G (fact T (Succ W) Shift [Zero;u;z]))
 (HC:derives G (Imp (lambda u) (classified P r k C A))) : derives G
 (Imp (lambda z) (classified J r (Succ k) F B)).
Proof.
 apply imp_intro;eapply ArithmeticTypedClassRecovery.lift;
 [apply under;exact MP|apply under;exact MS|apply under;exact CB|apply under;exact CN|apply under;exact MJ|apply under;exact CO|apply under;exact CA|apply under;exact HI|apply under;exact HA|].
 eapply imp_elim;[apply under;exact HC|].
 eapply ArithmeticTypedShiftLambda.reflect;[apply under;exact MW|apply under;exact HU|apply here].
Defined.
Definition lift G P S J V T K r k C n D E A u Y B Cnew Dnew z
 (MP:derives G (conditions P))
 (MS:derives G (ArithmeticTypingShiftSetup.conditions S))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (MJ:derives G (conditions J))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound S) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound S) (normal_bound J)))
 (MV:derives G (ArithmeticWorkerConstructionSetup.conditions V))
 (MT:derives G (ArithmeticTypingShiftSetup.conditions T))
 (MK:derives G (conditions K))
 (CH:derives G (ArithmeticTypedReplacementLift.cover V T))
 (DO:derives G (Le (ArithmeticTypingShiftSetup.out_bound T) (syntax_bound K)))
 (DA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound T) (normal_bound K)))
 (DW:derives G (Le (ArithmeticWorkerConstructionSetup.destination_bound V) (worker_bound K)))
 (DS:derives G (Le (syntax_bound (ArithmeticWorkerConstructionSetup.source V)) (ArithmeticTypingShiftSetup.src_bound T)))
 (DN:derives G (Le (normal_bound (ArithmeticWorkerConstructionSetup.source V)) (ArithmeticTypingShiftSetup.src_bound T)))
 (CJ:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport V)) (syntax_bound J)))
 (NE:derives G (ArithmeticWorkerConstructionSyntax.source_environment V n E))
 (HF:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (ArithmeticWorkerConstructionSetup.lifts V) E Y))
 (HR:derives G (ArithmeticWorkerConstructionSyntax.rooted V n (ArithmeticLiftedEnvironmentSyntax.lifted Y)))
 (BS:derives G (Le B (ArithmeticWorkerConstructionSyntax.range_bound V)))
 (HA:derives G (ArithmeticWorkerConstructionSyntax.shifted V Zero A B))
 (HD:derives G (ArithmeticTypedReplacementLift.insertion T n D Dnew))
 (HU:derives G (ArithmeticWorkerConstructionSyntax.shifted V Zero u z))
 (HI:derives G (ArithmeticContextInsertionSyntax.insertion (ArithmeticTypingShiftSetup.insert_table S) (Succ (ArithmeticTypingShiftSetup.context_bound S)) k C Zero Cnew))
 (HE:derives G (entry P (ArithmeticWorkerConstructionSetup.source V) r k C n D E A u)) : derives G
 (entry J K r (Succ k) Cnew (Succ n) Dnew (ArithmeticLiftedEnvironmentSyntax.lifted Y) B z).
Proof.
 apply and_intro.
 - eapply ArithmeticTypedLiftReplacement.lift;
   [exact MV|exact MT|exact MK|exact CH|exact DO|exact DA|exact DW|exact DS|exact DN|
    exact NE|exact HF|exact HR|exact BS|exact HA|exact HD|exact HU|eapply and_left;exact HE].
 - eapply classifier;
   [exact MP|exact MS|exact CB|exact CN|exact MJ|exact CO|exact CA|
    exact (ArithmeticHereditaryNaturalitySetup.completion_model G (ArithmeticWorkerConstructionSetup.transport V)
     (ArithmeticWorkerConstructionSetup.transport_conditions G V MV))|exact HI| |exact HU|eapply and_right;exact HE].
   eapply ArithmeticModelCarrier.original_fact;[exact CJ|
    exact (ArithmeticHereditaryNaturalitySetup.completion_model G (ArithmeticWorkerConstructionSetup.transport V)
     (ArithmeticWorkerConstructionSetup.transport_conditions G V MV))|exact (original_model G J MJ)|exact HA].
Defined.
End ArithmeticTypedLiftEntries.
Print Assumptions ArithmeticTypedLiftEntries.lift.
