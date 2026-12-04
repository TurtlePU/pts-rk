(** Construct shift/single-substitution cancellation. Identity replacement
    and the insertion table are constructed, not assumed successful outputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup ArithmeticEnvironmentInsertionProgram ArithmeticEnvironmentInsertionLift ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplacementTotality ArithmeticPushEnvironmentViews ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticInputReplacementSyntax ArithmeticInputReplacement.
Module ArithmeticInputReplacementCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticInputReplacementSyntax.ArithmeticInputReplacementSyntax.
Definition rooted_equal G P n E F (HE:derives G (Eq E F)) (HR:derives G (rooted P n E)) : derives G (rooted P n F).
Proof.
 pose proof (eq_subst G E F (rooted (rename_parameters S P) (shift_term n) (Var 0))) as D.
 unfold inst in D;rewrite !rooted_subst,!parameters_inst,!instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition extension G P r n E t u s (HM:derives G (ArithmeticWorkerConstructionSetup.conditions P))
 (HF:derives G (source_call P r n E t t)) (HR:derives G (rooted P n (binary GExtend E u)))
 (HS:derives G (shifted P Zero t s)) (BS:derives G (Le s (range_bound P))) :
 derives G (target_call P r n (binary GExtend E u) s t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticWorkerConstructionSetup.conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?range_bound_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite source_call_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?range_bound_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite rooted_rename in PHR;cbn [map rename_term] in PHR;rewrite ?binary_rename,?range_bound_rename in PHR.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite shifted_rename in PHS;cbn [map rename_term] in PHS;rewrite ?binary_rename,?range_bound_rename in PHS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS;rewrite ?binary_rename,?range_bound_rename in PBS.
 eapply ex_elim;[exact (ArithmeticEnvironmentInsertionProgram.exists_model G (insertion_bound P) (Succ (insertion_bound P)))|].
 unfold shift_formula;rewrite target_call_rename;cbn [rename_term];rewrite binary_rename.
 match goal with |-derives ?C _=>assert (HC:derives C (conditions (rename_parameters S P) (Var 0))) by
  (apply and_intro;[apply under;exact PHM|eapply and_right;apply here]) end.
 eapply ArithmeticInputReplacement.construct;
 [exact HC|apply under;exact PHF|apply zero|apply under;exact PHR| |apply under;exact PHS|apply under;exact PBS].
 eapply ArithmeticEnvironmentInsertionLift.at_zero;
 [exact (insert_model _ _ _ HC)|apply reflexive|eapply ArithmeticWorkerConstructionOperations.state_bound;
  [apply under;exact PHM|apply under;exact PHR]].
Defined.
Definition with_identity G P I r n E t u s
 (HM:derives G (ArithmeticWorkerConstructionSetup.conditions P))
 (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I))
 (CB:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticHereditaryNormalSetup.syntax_bound (source P))))
 (CW:derives G (Le (ArithmeticIdentityReplaceSetup.worker_bound I) (worker_bound P)))
 (BR:derives G (Le r (ArithmeticIdentityReplaceSetup.syntax_bound I)))
 (HN:derives G (ArithmeticIdentityReplaceSyntax.normal true I n t))
 (HI:derives G (ArithmeticIdentityReplaceSyntax.identity I n E))
 (HR:derives G (rooted P n (binary GExtend E u)))
 (HS:derives G (shifted P Zero t s)) (BS:derives G (Le s (range_bound P))) :
 derives G (target_call P r n (binary GExtend E u) s t).
Proof.
 eapply extension;[exact HM| |exact HR|exact HS|exact BS].
 exact (ArithmeticHereditaryCarrier.two_model_fact G _ _ _ _ _ _ _ _ Replace [r;n;E;t;t] CW CB
  (ArithmeticIdentityReplaceSetup.original_model G I MI)
  (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P HM))
  (ArithmeticIdentityReplaceSetup.worker_model G I MI)
  (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P HM))
  (ArithmeticIdentityReplacementTotality.replace_identity G true I r n E t MI BR HN HI)).
Defined.
Definition with_push G P I r n F t u s
 (HM:derives G (ArithmeticWorkerConstructionSetup.conditions P))
 (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I))
 (CB:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticHereditaryNormalSetup.syntax_bound (source P))))
 (CW:derives G (Le (ArithmeticIdentityReplaceSetup.worker_bound I) (worker_bound P)))
 (BR:derives G (Le r (ArithmeticIdentityReplaceSetup.syntax_bound I)))
 (HN:derives G (ArithmeticIdentityReplaceSyntax.normal true I n t))
 (HP:derives G (fact (ArithmeticIdentityReplaceSetup.source_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) (slot Push) [Zero;n;u;F]))
 (HR:derives G (rooted P n F)) (HS:derives G (shifted P Zero t s)) (BS:derives G (Le s (range_bound P))) :
 derives G (target_call P r n F s t).
Proof.
 pose proof (push 1 (ArithmeticIdentityReplaceSetup.syntax_bound I) G _ HM) as PHM;unfold raise in PHM;rewrite ArithmeticWorkerConstructionSetup.conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?range_bound_rename in PHM.
 pose proof (push 1 (ArithmeticIdentityReplaceSetup.syntax_bound I) G _ MI) as PMI;unfold raise in PMI;rewrite ArithmeticIdentityReplaceSetup.conditions_rename in PMI;cbn [map rename_term] in PMI;rewrite ?binary_rename,?range_bound_rename in PMI.
 pose proof (push 1 (ArithmeticIdentityReplaceSetup.syntax_bound I) G _ CB) as PCB;unfold raise in PCB;cbn [rename_formula] in PCB;cbn [map rename_term] in PCB;rewrite ?binary_rename,?range_bound_rename in PCB.
 pose proof (push 1 (ArithmeticIdentityReplaceSetup.syntax_bound I) G _ CW) as PCW;unfold raise in PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW;rewrite ?binary_rename,?range_bound_rename in PCW.
 pose proof (push 1 (ArithmeticIdentityReplaceSetup.syntax_bound I) G _ BR) as PBR;unfold raise in PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR;rewrite ?binary_rename,?range_bound_rename in PBR.
 pose proof (push 1 (ArithmeticIdentityReplaceSetup.syntax_bound I) G _ HN) as PHN;unfold raise in PHN;rewrite ArithmeticIdentityReplaceSyntax.normal_rename in PHN;cbn [map rename_term] in PHN;rewrite ?binary_rename,?range_bound_rename in PHN.
 pose proof (push 1 (ArithmeticIdentityReplaceSetup.syntax_bound I) G _ HR) as PHR;unfold raise in PHR;rewrite rooted_rename in PHR;cbn [map rename_term] in PHR;rewrite ?binary_rename,?range_bound_rename in PHR.
 pose proof (push 1 (ArithmeticIdentityReplaceSetup.syntax_bound I) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS;cbn [map rename_term] in PHS;rewrite ?binary_rename,?range_bound_rename in PHS.
 pose proof (push 1 (ArithmeticIdentityReplaceSetup.syntax_bound I) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS;rewrite ?binary_rename,?range_bound_rename in PBS.
 pose proof (ArithmeticPushEnvironmentViews.base_view G _ _ _ _ n u F (ArithmeticIdentityReplaceSetup.source_model G I MI) HP) as HV.
 unfold ArithmeticPushEnvironmentViews.base_result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite target_call_rename.
 eapply ArithmeticFactTransport.transport;[|eapply with_identity;
  [apply under;exact PHM|apply under;exact PMI|apply under;exact PCB|apply under;exact PCW|
   apply under;exact PBR|apply under;exact PHN|eapply and_right;apply here| |
   apply under;exact PHS|apply under;exact PBS]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;eapply and_left;apply here|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]].
 - eapply rooted_equal;[eapply and_left;apply here|apply under;exact PHR].
Defined.
End ArithmeticInputReplacementCancellation.
Print Assumptions ArithmeticInputReplacementCancellation.extension.
Print Assumptions ArithmeticInputReplacementCancellation.with_identity.
Print Assumptions ArithmeticInputReplacementCancellation.with_push.
