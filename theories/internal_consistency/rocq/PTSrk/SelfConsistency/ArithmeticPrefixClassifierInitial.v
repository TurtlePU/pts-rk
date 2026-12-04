(** Initialize retained classifiers from the literal source classifier.
    Model inclusions are proved from the two actual least-model certificates. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticPrefixClassifierSyntax ArithmeticPrefixClassifierOperations.
Module ArithmeticPrefixClassifierInitial.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticPrefixClassifierSyntax.ArithmeticPrefixClassifierSyntax.
Definition point G P Q r m C A a av
 (MP:derives G (ArithmeticHereditaryNormalSetup.conditions P)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound P) (src_bound Q)))
 (CN:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound P) (src_bound Q)))
 (HN:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table P)
  (Succ (ArithmeticHereditaryNormalSetup.syntax_bound P)) Natural [a;av]))
 (HR:derives G (Le av r))
 (HT:derives G (ArithmeticTypedEnvironmentSyntax.typing P m C A (unary TSort a))) :
 derives G (entry Q r m C Zero A).
Proof.
 eapply ArithmeticPrefixClassifierOperations.initial;[exact MQ| |exact HR|].
 - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Natural [a;av] CB
    (ArithmeticHereditaryNormalSetup.original_model G P MP) (source_original G Q MQ) HN).
 - exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Typing
    [m;C;A;unary TSort a] CN CB (ArithmeticHereditaryNormalSetup.original_model G P MP)
    (source_original G Q MQ) (ArithmeticHereditaryNormalSetup.normal_model G P MP) (source_auxiliary G Q MQ) HT).
Defined.
Definition initialize G P Q r m C A
 (MP:derives G (ArithmeticHereditaryNormalSetup.conditions P)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound P) (src_bound Q)))
 (CN:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound P) (src_bound Q)))
 (HC:derives G (ArithmeticTypedEnvironmentSyntax.classified P r m C A)) :
 derives G (entry Q r m C Zero A).
Proof.
 pose proof (push 2 (ArithmeticTypedEnvironmentSyntax.range P) G _ MP) as PMP;unfold raise in PMP;
 rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PMP.
 pose proof (push 2 (ArithmeticTypedEnvironmentSyntax.range P) G _ MQ) as PMQ;unfold raise in PMQ;rewrite conditions_rename in PMQ.
 pose proof (push 2 (ArithmeticTypedEnvironmentSyntax.range P) G _ CB) as PCB;unfold raise in PCB;cbn [rename_formula] in PCB.
 pose proof (push 2 (ArithmeticTypedEnvironmentSyntax.range P) G _ CN) as PCN;unfold raise in PCN;cbn [rename_formula] in PCN.
 unfold ArithmeticTypedEnvironmentSyntax.classified in HC;eapply eliminate;[|exact HC].
 unfold raise;rewrite entry_rename;cbn [rename_term].
 eapply (point _ (ArithmeticHereditaryNormalSetup.up_parameters 2 P) (up_parameters 2 Q));
 [relax PMP|relax PMQ|relax PCB|relax PCN|eapply and_left;apply here|
  eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticPrefixClassifierInitial.
Print Assumptions ArithmeticPrefixClassifierInitial.initialize.
