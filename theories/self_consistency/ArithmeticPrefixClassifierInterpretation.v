(** Interpret a retained source classifier at an actual prefix.  Construct
    the amount-specific context model while reusing the reserved carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticOffsetContextData
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetClassifier
 ArithmeticFixedOriginInterpretation ArithmeticPrefixClassifierSyntax.
Module ArithmeticPrefixClassifierInterpretation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticPrefixClassifierSyntax.ArithmeticPrefixClassifierSyntax.
Definition basis G P r m C d A (HP:derives G (conditions P))
 (HE:derives G (entry P r m C d A)) :
 derives G (fact (scope_table P) (Succ (scope_bound P)) Context [m;C]).
Proof.
 pose proof (push 3 (src_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite conditions_rename in PHP.
 eapply eliminate;[|exact HE].
 unfold raise;rewrite fact_rename;cbn [map rename_term].
 eapply (ArithmeticTypingOffsetCarrier.typed_context _ (up_parameters 3 P));[relax PHP|].
 eapply and_left;eapply and_right;eapply and_right;apply here.
Defined.
Definition at_amount G P Q r m C d E A I
 (HP:derives G (conditions (ArithmeticTypingOffsetReamount.at_amount P d I)))
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (CO:derives G (Le (out_bound P) (ArithmeticHereditaryNormalSetup.syntax_bound Q)))
 (CA:derives G (Le (out_aux_bound P) (ArithmeticHereditaryNormalSetup.normal_bound Q)))
 (HI:derives G (ArithmeticOffsetContextData.insertion I (Succ (context_bound P)) m C Zero E))
 (HE:derives G (entry P r m C d A)) :
 derives G (ArithmeticTypedEnvironmentSyntax.classified Q r (Add m d) E A).
Proof.
 pose proof (push 3 (src_bound P) G _ HP) as PHP;unfold raise in PHP;
 rewrite conditions_rename,ArithmeticTypingOffsetReamount.at_amount_rename in PHP.
 pose proof (push 3 (src_bound P) G _ HQ) as PHQ;unfold raise in PHQ;
 rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (push 3 (src_bound P) G _ CO) as PCO;unfold raise in PCO;cbn [rename_formula] in PCO.
 pose proof (push 3 (src_bound P) G _ CA) as PCA;unfold raise in PCA;cbn [rename_formula] in PCA.
 pose proof (push 3 (src_bound P) G _ HI) as PHI;unfold raise in PHI;
 rewrite ArithmeticOffsetContextData.insertion_rename in PHI.
 eapply eliminate;[|exact HE].
 unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.classified_rename;cbn [rename_term].
 eapply (ArithmeticTypingOffsetClassifier.transport _
  (ArithmeticTypingOffsetReamount.at_amount (up_parameters 3 P) (up 3 d) (up 3 I)));
 [relax PHP|relax PHQ|relax PCO|relax PCA|apply zero|relax PHI| | | |].
 - eapply and_right;eapply and_right;eapply and_right;apply here.
 - eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_left;eapply and_right;eapply and_right;apply here.
Defined.
Definition classify G P Q r m C d E A (HP:derives G (conditions P))
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (CO:derives G (Le (out_bound P) (ArithmeticHereditaryNormalSetup.syntax_bound Q)))
 (CA:derives G (Le (out_aux_bound P) (ArithmeticHereditaryNormalSetup.normal_bound Q)))
 (HA:derives G (Le d (amount P)))
 (HS:derives G (ArithmeticTypedOffsetPrefix.state P m C d E))
 (HB:derives G (Le E (ArithmeticFixedOriginInterpretation.seed P)))
 (HE:derives G (entry P r m C d A)) :
 derives G (ArithmeticTypedEnvironmentSyntax.classified Q r (Add m d) E A).
Proof.
 pose proof (basis G P r m C d A HP HE) as SC.
 pose proof (renaming _ _ Datatypes.S SC) as PSC;rewrite fact_rename in PSC;cbn [map rename_term] in PSC.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S CO) as PCO;cbn [rename_formula] in PCO.
 pose proof (renaming _ _ Datatypes.S CA) as PCA;cbn [rename_formula] in PCA.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTypedOffsetPrefix.state_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;rewrite ArithmeticFixedOriginInterpretation.order_rename,
  ArithmeticFixedOriginInterpretation.seed_rename in PHB.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite entry_rename in PHE.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G P d HP HA)|].
 unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.classified_rename;cbn [rename_term].
 eapply (at_amount _ (rename_parameters Datatypes.S P));
 [eapply and_right;apply here|relax PHQ|relax PCO|relax PCA| |relax PHE].
 eapply (ArithmeticTypedOffsetPrefix.realize _ (ArithmeticTypingOffsetReamount.at_amount
  (rename_parameters Datatypes.S P) (shift_term d) (Var 0)));
 [eapply and_right;apply here|relax PSC|relax PHS|relax PHB].
Defined.
End ArithmeticPrefixClassifierInterpretation.
Print Assumptions ArithmeticPrefixClassifierInterpretation.classify.
