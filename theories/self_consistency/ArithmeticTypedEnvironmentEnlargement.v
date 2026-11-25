(** Enlarging a source model cannot expose unchecked entries: use the
    existing lookup witness, export it, and identify both types by ORIGINAL
    lookup functionality. Both source lookup totality and typed entries persist. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticLookupFunctionality ArithmeticContextLookupCoverage ArithmeticTypedEnvironmentCompletion ArithmeticTypedEnvironmentCarrier.
Module ArithmeticTypedEnvironmentEnlargement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedEnvironmentCompletion.ArithmeticTypedEnvironmentCompletion ArithmeticTypedEnvironmentCarrier.ArithmeticTypedEnvironmentCarrier.
Definition from_lookup G P J Q r k C n D E i A
 (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (CN:derives G (Le (normal_bound P) (normal_bound J)))
 (HE:derives G (complete P Q r k C n D E))
 (HI:derives G (Le (Succ i) k)) (HL:derives G (lookup J C i A)) : derives G (witness J Q r k C n D E i A).
Proof.
 pose proof (renaming _ _ S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (renaming _ _ S MJ) as PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (renaming _ _ S CB) as PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (renaming _ _ S CN) as PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 pose proof (renaming _ _ S HE) as PHE;rewrite complete_rename in PHE;cbn [map rename_term] in PHE.
 pose proof (renaming _ _ S HI) as PHI;cbn [rename_formula] in PHI;cbn [map rename_term] in PHI.
 pose proof (renaming _ _ S HL) as PHL;rewrite lookup_rename in PHL;cbn [map rename_term] in PHL.
 eapply ex_elim;[exact (ArithmeticContextLookupCoverage.use G (syntax_bound P) (syntax_table P) k C i (and_left _ _ _ HE) HI)|].
 unfold shift_formula;rewrite witness_rename.
 eapply (witness_type_equal _ _ _ _ _ _ _ _ _ _ (Var 0)).
 - eapply ArithmeticLookupFunctionality.lookup_unique.
   + exact (original_model _ (rename_parameters S J) (under _ _ _ PMJ)).
   + eapply (syntax_inclusion _ (rename_parameters S P) (rename_parameters S J));
     [relax PMP|relax PMJ|relax PCB|eapply and_right;apply here].
   + relax PHL.
 - eapply (witness_inclusion _ (rename_parameters S P) (rename_parameters S J));
   [relax PMP|relax PMJ|relax PCB|relax PCN|].
   eapply ArithmeticTypedEnvironment.use;
   [eapply and_right;relax PHE|relax PHI|eapply and_right;apply here].
Defined.
Definition entries_inclusion G P J Q r k C n D E
 (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (CN:derives G (Le (normal_bound P) (normal_bound J)))
 (HE:derives G (complete P Q r k C n D E))
 : derives G (entries J Q r k C n D E).
Proof.
 pose proof (push 2 (syntax_bound J) G _ MP) as PMP;unfold raise in PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (push 2 (syntax_bound J) G _ MJ) as PMJ;unfold raise in PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (push 2 (syntax_bound J) G _ CB) as PCB;unfold raise in PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (push 2 (syntax_bound J) G _ CN) as PCN;unfold raise in PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 pose proof (push 2 (syntax_bound J) G _ HE) as PHE;unfold raise in PHE;rewrite complete_rename in PHE;cbn [map rename_term] in PHE.
 unfold entries;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (from_lookup _ (up_parameters 2 P) (up_parameters 2 J) (up_parameters 2 Q));
 [relax PMP|relax PMJ|relax PCB|relax PCN|relax PHE|apply under,here|apply here].
Defined.
Definition source_enlarge G P J Q r k C n D E
 (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (CN:derives G (Le (normal_bound P) (normal_bound J)))
 (HE:derives G (complete P Q r k C n D E))
 : derives G (complete J Q r k C n D E).
Proof.
 apply and_intro.
 - eapply ArithmeticContextLookupCoverage.transfer;
   [exact (original_model G P MP)|exact (original_model G J MJ)|exact CB|eapply and_left;exact HE].
 - apply and_intro;[eapply and_left;eapply and_right;exact HE|].
   apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HE|].
   eapply entries_inclusion;[exact MP|exact MJ|exact CB|exact CN|exact HE].
Defined.
End ArithmeticTypedEnvironmentEnlargement.
Print Assumptions ArithmeticTypedEnvironmentEnlargement.source_enlarge.
