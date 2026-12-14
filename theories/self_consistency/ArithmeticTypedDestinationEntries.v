(** Typed entry witnesses survive enlargement of the destination models.
    Replacement, lookup and typing are exported through proved least inclusion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticHereditaryProgram ArithmeticTypedEnvironmentCarrier ArithmeticTypedDestinationCarriers.
Module ArithmeticTypedDestinationEntries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition replacement_inclusion G Q J r n D E A u
 (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound Q) (syntax_bound J)))
 (CN:derives G (Le (normal_bound Q) (normal_bound J)))
 (CW:derives G (Le (worker_bound Q) (worker_bound J)))
 (HR:derives G (replacement Q r n D E A u)) : derives G (replacement J r n D E A u).
Proof.
 pose proof (renaming _ _ S MQ) as PMQ;rewrite conditions_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (renaming _ _ S MJ) as PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (renaming _ _ S CB) as PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (renaming _ _ S CN) as PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 pose proof (renaming _ _ S CW) as PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite replacement_rename.
 eapply ArithmeticTypedEnvironment.replacement_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker _ (rename_parameters S Q) (rename_parameters S J) ArithmeticHereditaryProgram.Replace);
   [relax PMQ|relax PMJ|relax PCB|relax PCW|eapply and_left;eapply and_right;apply here].
 - eapply (ArithmeticTypedEnvironmentCarrier.typing_inclusion _ (rename_parameters S Q) (rename_parameters S J));
   [relax PMQ|relax PMJ|relax PCB|relax PCN|eapply and_right;eapply and_right;apply here].
Defined.
Definition entry_inclusion G P Q J r k C n D E A u
 (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound Q) (syntax_bound J)))
 (CN:derives G (Le (normal_bound Q) (normal_bound J)))
 (CW:derives G (Le (worker_bound Q) (worker_bound J)))
 (HE:derives G (entry P Q r k C n D E A u)) : derives G (entry P J r k C n D E A u).
Proof. apply and_intro;[eapply replacement_inclusion;
 [exact MQ|exact MJ|exact CB|exact CN|exact CW|eapply and_left;exact HE]|eapply and_right;exact HE]. Defined.
Definition witness_inclusion G P Q J r k C n D E i A
 (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound Q) (syntax_bound J)))
 (CN:derives G (Le (normal_bound Q) (normal_bound J)))
 (CW:derives G (Le (worker_bound Q) (worker_bound J)))
 (HE:derives G (witness P Q r k C n D E i A)) : derives G (witness P J r k C n D E i A).
Proof.
 pose proof (renaming _ _ S MQ) as PMQ;rewrite conditions_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (renaming _ _ S MJ) as PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (renaming _ _ S CB) as PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (renaming _ _ S CN) as PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 pose proof (renaming _ _ S CW) as PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite witness_rename.
 eapply ArithmeticTypedEnvironment.witness_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker _ (rename_parameters S Q) (rename_parameters S J) ArithmeticHereditaryProgram.EnvGet);
   [relax PMQ|relax PMJ|relax PCB|relax PCW|eapply and_left;eapply and_right;apply here].
 - eapply entry_inclusion;[relax PMQ|relax PMJ|relax PCB|relax PCN|relax PCW|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypedDestinationEntries.
Print Assumptions ArithmeticTypedDestinationEntries.replacement_inclusion.
Print Assumptions ArithmeticTypedDestinationEntries.witness_inclusion.
