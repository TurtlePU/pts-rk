(** Input insertion preserves successful replacement constructively.
    Five original source cases suffice; the output and ambient are unchanged. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula
 ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionDeductions
 ArithmeticInputReplacementSyntax ArithmeticInputReplacementBranches.
Module ArithmeticInputReplacement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments.ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax
 ArithmeticInputReplacementSyntax.ArithmeticInputReplacementSyntax ArithmeticInputReplacementBranches.ArithmeticInputReplacementBranches.
Definition point_step G P J t r n E u k F s (HM:derives G (conditions P J))
 (HP:derives G (before (property P J) t)) (HF:derives G (source_call P r n E t u))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (HS:derives G (shifted P k t s)) (BS:derives G (Le s (range_bound P))) : derives G (target_call P r n F s u).
Proof.
 eapply ArithmeticHereditaryFacts.cases;
 [|exact (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P (core_conditions G P J HM)))|exact HF].
 split;[exact (sort_branch G P J r n E t u k F s HM HF HK HR HI HS BS)|].
 split;[exact (variable_branch G P J r n E t u k F s HM HF HK HR HI HS BS)|].
 split;[exact (binder_branch G P J false r n E t u k F s HM HF HP HK HR HI HS BS)|].
 split;[exact (binder_branch G P J true r n E t u k F s HM HF HP HK HR HI HS BS)|].
 split;[exact (application_branch G P J r n E t u k F s HM HF HP HK HR HI HS BS)|exact tt].
Defined.
Definition at_step G P J t (HM:derives G (conditions P J))
 (HP:derives G (before (property P J) t)) : derives G (at_code P J t).
Proof.
 pose proof (push 7 (range_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (range_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro.
 eapply (point_step _ (up_parameters 7 P));
 [relax PM|relax PP|apply under,under,under,under,here|apply under,under,under,here|
  apply under,under,here|apply under,here|apply here|].
 relax (variable_bound 7 (range_bound P) G 0 ltac:(lia)).
Defined.
Definition all_properties G P J (HM:derives G (conditions P J)) : derives G (All (property P J)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P J)) end.
 apply here.
Defined.
Definition construct G P J r n E t u k F s (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E t u)) (HK:derives G (Le k n))
 (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (HS:derives G (shifted P k t s)) (BS:derives G (Le s (range_bound P))) : derives G (target_call P r n F s u).
Proof.
 pose proof (all_elim G _ t (all_properties G P J HM)) as HP;rewrite property_inst in HP.
 exact (use_at G P J t r n E u k F s HM HP HF HK HR HI HS BS).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 41
 (All (let P:=rename_parameters S ArithmeticWorkerConstructionDeductions.parameters_at in
 Imp (conditions P (Var 0)) (All (property P (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;repeat apply all_intro;apply imp_intro,all_properties,here. Defined.
End ArithmeticInputReplacement.
Print Assumptions ArithmeticInputReplacement.all_properties.
Print Assumptions ArithmeticInputReplacement.construct.
Print Assumptions ArithmeticInputReplacement.universal.
