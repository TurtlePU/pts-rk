(** The original lambda rank classifier survives binder insertion.
    Source and target finite models are separate, with explicit acyclic bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax.
Module ArithmeticTypedClassShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition source_typing G P Q n C A U
 (MP:derives G (conditions P)) (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (HT:derives G (typing P n C A U)) : derives G
 (fact (ArithmeticTypingShiftSetup.src_aux Q) (Succ (ArithmeticTypingShiftSetup.src_bound Q))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;C;A;U]).
Proof. exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Typing [n;C;A;U]
 CN CB (original_model G P MP) (ArithmeticTypingShiftSetup.source_original G Q MQ)
 (normal_model G P MP) (ArithmeticTypingShiftSetup.source_auxiliary G Q MQ) HT). Defined.
Definition value G P Q J r n C A D B a av
 (MP:derives G (conditions P)) (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (MJ:derives G (conditions J))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound Q) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound Q) (normal_bound J)))
 (HI:derives G (ArithmeticContextInsertionSyntax.insertion
 (ArithmeticTypingShiftSetup.insert_table Q) (Succ (ArithmeticTypingShiftSetup.context_bound Q)) n C Zero D))
 (HS:derives G (fact (ArithmeticTypingShiftSetup.shift_table Q) (Succ (ArithmeticTypingShiftSetup.shift_bound Q)) Shift [Zero;A;B]))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (HR:derives G (Le av r)) (HT:derives G (typing P n C A (unary TSort a))) : derives G (classified J r (Succ n) D B).
Proof.
 pose proof (ArithmeticModelCarrier.original_fact G _ _ _ _ Natural [a;av] CB
  (original_model G P MP) (ArithmeticTypingShiftSetup.source_original G Q MQ) HN) as HNQ.
 pose proof (source_typing G P Q n C A (unary TSort a) MP MQ CB CN HT) as HTQ.
 assert (HU:derives G (fact (ArithmeticTypingShiftSetup.shift_table Q) (Succ (ArithmeticTypingShiftSetup.shift_bound Q))
  Shift [Zero;unary TSort a;unary TSort a])).
 { eapply ArithmeticTypingShiftOperations.classifier_shift;[exact MQ|apply zero| |exact HNQ].
   eapply transitive;[apply reflects;exact (field_bound G _ _
    (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;C;A;unary TSort a] 3 HTQ)|
    exact (ArithmeticTypingShiftCarrier.source_replacement_bound G Q MQ)]. }
 pose proof (ArithmeticTypingShift.typing_transport G Q n C A (unary TSort a) Zero D B (unary TSort a) MQ HTQ HI HS HU) as HD.
 eapply ArithmeticTypedEnvironment.class_intro.
 - eapply ArithmeticModelCarrier.original_fact;[exact CO|exact (ArithmeticTypingShiftSetup.target_original G Q MQ)|
   exact (original_model G J MJ)|exact (ArithmeticTypingShiftCarrier.old_fact G Q Natural [a;av] MQ HNQ)].
 - exact HR.
 - exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Typing
   [Succ n;D;B;unary TSort a] CA CO (ArithmeticTypingShiftSetup.target_original G Q MQ) (original_model G J MJ)
   (ArithmeticTypingShiftSetup.target_auxiliary G Q MQ) (normal_model G J MJ) (and_right _ _ _ HD)).
Defined.
Definition lift G P Q J r n C A D B
 (MP:derives G (conditions P)) (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (MJ:derives G (conditions J))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound Q) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound Q) (normal_bound J)))
 (HI:derives G (ArithmeticContextInsertionSyntax.insertion
 (ArithmeticTypingShiftSetup.insert_table Q) (Succ (ArithmeticTypingShiftSetup.context_bound Q)) n C Zero D))
 (HS:derives G (fact (ArithmeticTypingShiftSetup.shift_table Q) (Succ (ArithmeticTypingShiftSetup.shift_bound Q)) Shift [Zero;A;B]))
 (HC:derives G (classified P r n C A)) : derives G (classified J r (Succ n) D B).
Proof.
 pose proof (push 2 (range P) G _ MP) as PMP;unfold raise in PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (push 2 (range P) G _ MQ) as PMQ;unfold raise in PMQ;rewrite ArithmeticTypingShiftSetup.conditions_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (push 2 (range P) G _ CB) as PCB;unfold raise in PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (push 2 (range P) G _ CN) as PCN;unfold raise in PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 pose proof (push 2 (range P) G _ MJ) as PMJ;unfold raise in PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (push 2 (range P) G _ CO) as PCO;unfold raise in PCO;cbn [rename_formula] in PCO;cbn [map rename_term] in PCO.
 pose proof (push 2 (range P) G _ CA) as PCA;unfold raise in PCA;cbn [rename_formula] in PCA;cbn [map rename_term] in PCA.
 pose proof (push 2 (range P) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticContextInsertionSyntax.insertion_rename in PHI;cbn [map rename_term] in PHI.
 pose proof (push 2 (range P) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
 unfold classified in HC;eapply eliminate;[|exact HC].
 unfold raise;rewrite classified_rename;cbn [rename_term].
 eapply (value _ (up_parameters 2 P) (ArithmeticTypingShiftSetup.up_parameters 2 Q) (up_parameters 2 J));
 [relax PMP|relax PMQ|relax PCB|relax PCN|relax PMJ|relax PCO|relax PCA|relax PHI|relax PHS|
 eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypedClassShift.
Print Assumptions ArithmeticTypedClassShift.lift.
