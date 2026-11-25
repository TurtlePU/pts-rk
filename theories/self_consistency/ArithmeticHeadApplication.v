(** Application preserves an accepted counted head path and its exact count.
    The enlarged normal and path tables remain fixed during the induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticCallSyntax
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticHeadPathProgram ArithmeticStandardBounds ArithmeticHeadApplicationParameters
 ArithmeticHeadApplicationBounds ArithmeticHeadApplicationSetup ArithmeticHeadApplicationSyntax ArithmeticHeadApplicationWeak.
Module ArithmeticHeadApplication.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHeadApplicationParameters.ArithmeticHeadApplicationParameters
 ArithmeticHeadApplicationBounds.ArithmeticHeadApplicationBounds
 ArithmeticHeadApplicationSetup.ArithmeticHeadApplicationSetup
 ArithmeticHeadApplicationSyntax.ArithmeticHeadApplicationSyntax
 ArithmeticHeadApplicationWeak.ArithmeticHeadApplicationWeak.
Definition identity_branch G P n t j u x (HM:derives G (conditions P))
 (HB:derives G (Le (ArithmeticHeadPathProgram.query n (application t x) j (application u x)) (limit P))) :
 branch ArithmeticHeadPathProgram.identity_rule G (path_bound P) (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P))
 (ArithmeticHeadPathProgram.query n t j u) (output P n t j u x).
Proof.
 pose proof (push 2 (path_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (path_bound P) G _ HB) as PB;unfold raise,ArithmeticHeadPathProgram.query in PB;
 cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map rename_term] in PB;rewrite !application_rename,limit_rename in PB.
 unfold branch,raise;rewrite output_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 3 eq_refl (here _ _)) as EU
 end.
 match goal with |-derives ?C _=>assert (TU:derives C (Eq (application (up 2 t) (up 2 x)) (application (up 2 u) (up 2 x)))) end.
 { apply binary_equal;[eapply transitivity;[apply symmetry;exact ET|exact EU]|apply eq_reflexivity]. }
 unfold output;eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|exact EJ|exact TU|].
 eapply ArithmeticHeadPathProgram.identity;[apply target_path_model;apply under;exact PM|].
 eapply left_equality;[apply symmetry;apply ArithmeticFactTransport.call_equal|apply under;exact PB].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EJ|split;[exact TU|exact tt]]]].
Defined.
Definition step_branch G P n t j u x (HM:derives G (conditions P))
 (HP:derives G (before (property P) j)) (HX:derives G (scope P n x))
 (HB:derives G (Le (ArithmeticHeadPathProgram.query n (application t x) j (application u x)) (limit P))) :
 branch ArithmeticHeadPathProgram.step_rule G (path_bound P) (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P))
 (ArithmeticHeadPathProgram.query n t j u) (output P n t j u x).
Proof.
 pose proof (push 6 (path_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (path_bound P) G _ HB) as PB;unfold raise,ArithmeticHeadPathProgram.query in PB;
 cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map rename_term] in PB;rewrite !application_rename,limit_rename in PB.
 pose proof (push 6 (path_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 6 (path_bound P) G _ HX) as PX;unfold raise in PX;rewrite scope_rename in PX.
 unfold branch,raise;rewrite output_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P))
 (ArithmeticHeadPathProgram.query n t j u) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule (source_table P) (Succ (source_bound P)) (path_table P) (Succ (path_bound P))
 (ArithmeticHeadPathProgram.query n t j u) 0 Context [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK
 end.
 match goal with |-derives ?C _=>assert (WK:derives C (fact (up 6 (source_table P)) (Succ (up 6 (source_bound P))) Context
 [up 6 n;up 6 t;Var 4;Var 5])) end.
 { eapply ArithmeticFactTransport.transport;[|exact WEAK].
   split;[exact EN|split;[exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 unfold output;eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|exact EJ|apply eq_reflexivity|].
 eapply ArithmeticHeadPathProgram.step;[apply target_path_model;apply under;exact PM| | | | |].
 - eapply use_at.
   + eapply prior_value;[apply under;exact PP|eapply right_equality;[exact EJ|apply reflexive]].
   + eapply ArithmeticFactTransport.transport;[|exact PATH].
     split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]].
   + apply under;exact PX.
 - eapply lift_weak;[apply under;exact PM|exact WK|apply under;exact PX].
 - eapply witness_cover;exact WK.
 - eapply target_cover;[exact WK|apply under;exact PX].
 - eapply left_equality;[apply symmetry;apply ArithmeticFactTransport.call_equal|apply under;exact PB].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EJ|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition point_step G P j n t u x (HM:derives G (conditions P))
 (HP:derives G (before (property P) j)) (HF:derives G (source P n t j u)) (HX:derives G (scope P n x)) :
 derives G (output P n t j u x).
Proof.
 pose proof (root_bound G P n t j u x HF HX) as HB.
 eapply ArithmeticHeadPathProgram.cases;[|exact (path_model G P HM)|exact HF].
 split;[exact (identity_branch G P n t j u x HM HB)|].
 split;[exact (step_branch G P n t j u x HM HP HX HB)|exact tt].
Defined.
Definition at_step G P j (HM:derives G (conditions P)) (HP:derives G (before (property P) j)) : derives G (at_code P j).
Proof.
 pose proof (push 4 (base P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (base P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_lifted G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here.
Defined.
Definition construct G P j n t u x (HM:derives G (conditions P))
 (HF:derives G (source P n t j u)) (HX:derives G (scope P n x)) : derives G (output P n t j u x).
Proof. pose proof (all_elim G _ j (all_lifted G P HM)) as K;rewrite property_inst in K;exact (use_at G P j n t u x K HF HX). Defined.
End ArithmeticHeadApplication.
Print Assumptions ArithmeticHeadApplication.all_lifted.
Print Assumptions ArithmeticHeadApplication.construct.
