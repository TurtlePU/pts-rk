(** Recover the OLD typed entry for a lookup observed in a larger model.
    Keeping the original classifier carrier avoids circular lifting bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticLookupFunctionality ArithmeticContextLookupCoverage ArithmeticTypedEnvironmentCompletion ArithmeticTypedEnvironmentCarrier ArithmeticFactTransport.
Module ArithmeticTypedSourceRecovery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedEnvironmentCompletion.ArithmeticTypedEnvironmentCompletion ArithmeticTypedEnvironmentCarrier.ArithmeticTypedEnvironmentCarrier.
Definition lookup_recover G P J k C i A
 (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (HT:derives G (source_total P k C))
 (HI:derives G (Le (Succ i) k)) (HL:derives G (lookup J C i A)) : derives G (lookup P C i A).
Proof.
 pose proof (renaming _ _ S MP) as PMP;rewrite conditions_rename in PMP.
 pose proof (renaming _ _ S MJ) as PMJ;rewrite conditions_rename in PMJ.
 pose proof (renaming _ _ S CB) as PCB;cbn [rename_formula] in PCB.
 pose proof (renaming _ _ S HL) as PHL;rewrite lookup_rename in PHL.
 eapply ex_elim;[exact (ArithmeticContextLookupCoverage.use G (syntax_bound P) (syntax_table P) k C i HT HI)|].
 unfold shift_formula;rewrite lookup_rename.
 eapply ArithmeticFactTransport.transport;[|eapply and_right;apply here].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
 eapply ArithmeticLookupFunctionality.lookup_unique.
 - exact (original_model _ (rename_parameters S J) (under _ _ _ PMJ)).
 - eapply (syntax_inclusion _ (rename_parameters S P) (rename_parameters S J));
   [relax PMP|relax PMJ|relax PCB|eapply and_right;apply here].
 - relax PHL.
Defined.
Definition recover G P J Q r k C n D E i A
 (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (HE:derives G (complete P Q r k C n D E))
 (HI:derives G (Le (Succ i) k)) (HL:derives G (lookup J C i A)) : derives G (witness P Q r k C n D E i A).
Proof. eapply ArithmeticTypedEnvironment.use;[eapply and_right;exact HE|exact HI|].
 exact (lookup_recover G P J k C i A MP MJ CB (and_left _ _ _ HE) HI HL).
Defined.
End ArithmeticTypedSourceRecovery.
Print Assumptions ArithmeticTypedSourceRecovery.lookup_recover.
Print Assumptions ArithmeticTypedSourceRecovery.recover.
