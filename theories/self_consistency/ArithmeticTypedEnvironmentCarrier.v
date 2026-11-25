(** Source classifier/entry inclusion between actual finite models.
    The destination computation model and its witnesses are preserved. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment.
Module ArithmeticTypedEnvironmentCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition syntax_inclusion G P J op xs (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (HF:derives G (fact (syntax_table P) (Succ (syntax_bound P)) op xs)) :
 derives G (fact (syntax_table J) (Succ (syntax_bound J)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs CB (original_model G P MP) (original_model G J MJ) HF). Defined.
Definition typing_inclusion G P J k C t A
 (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (CN:derives G (Le (normal_bound P) (normal_bound J)))
 (HT:derives G (typing P k C t A)) : derives G (typing J k C t A).
Proof. exact (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound P) (normal_bound J) (syntax_bound P) (syntax_bound J)
 (syntax_table P) (syntax_table J) (normal_table P) (normal_table J) ArithmeticNormalizedProgram.Typing [k;C;t;A]
 CN CB (original_model G P MP) (original_model G J MJ) (normal_model G P MP) (normal_model G J MJ) HT). Defined.
Definition class_inclusion G P J r k C A
 (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (CN:derives G (Le (normal_bound P) (normal_bound J)))
 (HC:derives G (classified P r k C A)) : derives G (classified J r k C A).
Proof.
 pose proof (push 2 (range P) G _ MP) as PMP;unfold raise in PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (push 2 (range P) G _ MJ) as PMJ;unfold raise in PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (push 2 (range P) G _ CB) as PCB;unfold raise in PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (push 2 (range P) G _ CN) as PCN;unfold raise in PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 unfold classified in HC;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HC].
 unfold raise;rewrite classified_rename.
 eapply ArithmeticTypedEnvironment.class_intro.
 - eapply (syntax_inclusion _ (up_parameters 2 P) (up_parameters 2 J));[relax PMP|relax PMJ|relax PCB|eapply and_left;apply here].
 - eapply and_left;eapply and_right;apply here.
 - eapply (typing_inclusion _ (up_parameters 2 P) (up_parameters 2 J));[relax PMP|relax PMJ|relax PCB|relax PCN|eapply and_right;eapply and_right;apply here].
Defined.
Definition entry_inclusion G P J Q r k C n D E A u
 (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (CN:derives G (Le (normal_bound P) (normal_bound J)))
 (HE:derives G (entry P Q r k C n D E A u)) : derives G (entry J Q r k C n D E A u).
Proof.
 apply and_intro;[eapply and_left;exact HE|apply imp_intro].
 eapply class_inclusion;[relax MP|relax MJ|relax CB|relax CN|].
 eapply imp_elim;[eapply and_right;relax HE|apply here].
Defined.
Definition witness_inclusion G P J Q r k C n D E i A
 (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J)))
 (CN:derives G (Le (normal_bound P) (normal_bound J)))
 (HE:derives G (witness P Q r k C n D E i A)) : derives G (witness J Q r k C n D E i A).
Proof.
 pose proof (renaming _ _ S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (renaming _ _ S MJ) as PMJ;rewrite conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (renaming _ _ S CB) as PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB.
 pose proof (renaming _ _ S CN) as PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite witness_rename.
 eapply ArithmeticTypedEnvironment.witness_intro;[eapply and_left;eapply and_right;apply here|].
 eapply entry_inclusion;[relax PMP|relax PMJ|relax PCB|relax PCN|eapply and_right;eapply and_right;apply here].
Defined.
Definition witness_type_equal G P Q r k C n D E i A V (HA:derives G (Eq A V))
 (HW:derives G (witness P Q r k C n D E i A)) : derives G (witness P Q r k C n D E i V).
Proof.
 pose proof (eq_subst G A V (witness (rename_parameters S P) (rename_parameters S Q) (shift_term r) (shift_term k)
 (shift_term C) (shift_term n) (shift_term D) (shift_term E) (shift_term i) (Var 0))) as H.
 unfold inst in H;rewrite !witness_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HA HW).
Defined.
End ArithmeticTypedEnvironmentCarrier.
Print Assumptions ArithmeticTypedEnvironmentCarrier.class_inclusion.
Print Assumptions ArithmeticTypedEnvironmentCarrier.witness_inclusion.
