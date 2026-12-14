(** Destination enlargement preserves the completed typed environment,
    including scope, the actual normal-entry graph and every typed witness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticHereditaryProgram ArithmeticTypedEnvironmentCarrier ArithmeticTypedDestinationCarriers ArithmeticTypedDestinationEntries ArithmeticTypedEnvironmentCompletion.
Module ArithmeticTypedDestinationEnlargement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition entries_inclusion G P Q J r k C n D E
 (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound Q) (syntax_bound J)))
 (CN:derives G (Le (normal_bound Q) (normal_bound J)))
 (CW:derives G (Le (worker_bound Q) (worker_bound J)))
 (HE:derives G (entries P Q r k C n D E)) : derives G (entries P J r k C n D E).
Proof.
 pose proof (push 2 (syntax_bound P) G _ MQ) as PMQ;unfold raise in PMQ;rewrite conditions_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (push 2 (syntax_bound P) G _ MJ) as PMJ;unfold raise in PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (push 2 (syntax_bound P) G _ CB) as PCB;unfold raise in PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (push 2 (syntax_bound P) G _ CN) as PCN;unfold raise in PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 pose proof (push 2 (syntax_bound P) G _ CW) as PCW;unfold raise in PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW.
 pose proof (push 2 (syntax_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite entries_rename in PHE;cbn [map rename_term] in PHE.
 unfold entries;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (ArithmeticTypedDestinationEntries.witness_inclusion _ (up_parameters 2 P) (up_parameters 2 Q) (up_parameters 2 J));
 [relax PMQ|relax PMJ|relax PCB|relax PCN|relax PCW|].
 eapply ArithmeticTypedEnvironment.use_entries;[relax PHE|apply under,here|apply here].
Defined.
Definition environment_inclusion G P Q J r k C n D E
 (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound Q) (syntax_bound J)))
 (CN:derives G (Le (normal_bound Q) (normal_bound J)))
 (CW:derives G (Le (worker_bound Q) (worker_bound J)))
 (CE:derives G (Le (entry_bound Q) (entry_bound J)))
 (HE:derives G (environment P Q r k C n D E)) : derives G (environment P J r k C n D E).
Proof.
 apply and_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker G Q J ArithmeticHereditaryProgram.EnvScope);
   [exact MQ|exact MJ|exact CB|exact CW|eapply and_left;exact HE].
 - apply and_intro.
   + eapply ArithmeticTypedDestinationCarriers.normal_environment;
     [exact MQ|exact MJ|exact CB|exact CN|exact CE|eapply and_left;eapply and_right;exact HE].
   + eapply entries_inclusion;[exact MQ|exact MJ|exact CB|exact CN|exact CW|eapply and_right;eapply and_right;exact HE].
Defined.
Definition destination_enlarge G P Q J r k C n D E
 (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound Q) (syntax_bound J)))
 (CN:derives G (Le (normal_bound Q) (normal_bound J)))
 (CW:derives G (Le (worker_bound Q) (worker_bound J)))
 (CE:derives G (Le (entry_bound Q) (entry_bound J)))
 (HE:derives G (ArithmeticTypedEnvironmentCompletion.complete P Q r k C n D E)) :
 derives G (ArithmeticTypedEnvironmentCompletion.complete P J r k C n D E).
Proof. apply and_intro;[eapply and_left;exact HE|eapply environment_inclusion;
 [exact MQ|exact MJ|exact CB|exact CN|exact CW|exact CE|eapply and_right;exact HE]]. Defined.
End ArithmeticTypedDestinationEnlargement.
Print Assumptions ArithmeticTypedDestinationEnlargement.destination_enlarge.
