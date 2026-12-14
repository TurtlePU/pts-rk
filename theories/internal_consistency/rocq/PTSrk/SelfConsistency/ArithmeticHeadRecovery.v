(** Bounded remaining-count induction reconstructs actual paths at one fixed destination. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalStepProgram ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadPathDataBounds ArithmeticTermTowerBounds ArithmeticWeakPruningBounds ArithmeticWeakPruningSyntax ArithmeticBoundedWeakRecovery ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStrongInduction ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecoverySyntax ArithmeticHeadPathComposition ArithmeticStandardPrependCore ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticNormalizedFacts ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecoveryPrefix.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecoveryConditions ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFactTransport ArithmeticNormalizedProgram.
Module ArithmeticHeadRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticHeadRecoverySyntax.ArithmeticHeadRecoverySyntax
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticHeadRecoveryConditions.ArithmeticHeadRecoveryConditions
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition identity_branch G f i t k (HI:derives G (conditions f))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) k t))
 (HK:derives G (Le (Add k i) (f 14))) :
 branch ArithmeticHeadPathProgram.identity_rule G (f 4) (f 3) (Succ (f 2)) (f 5) (Succ (f 4))
 (ArithmeticHeadPathProgram.query (f 12) t i (f 15))
 (ArithmeticHeadPathProgram.fact (f 10) (f 11) (f 12) t i (f 15)).
Proof.
 pose proof (push 2 (f 4) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;rewrite conditions_rename in PHI;cbn [rename_term] in PHI.
 pose proof (push 2 (f 4) G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite ArithmeticHeadPathProgram.fact_rename in PHP;cbn [rename_term] in PHP.
 pose proof (push 2 (f 4) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term] in PHK.
 unfold branch,raise;rewrite ArithmeticHeadPathProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4)) Context
 [Var 0;Var 1;Zero;Var 1] [f 12;t;i;f 15] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4)) Context
 [Var 0;Var 1;Zero;Var 1] [f 12;t;i;f 15] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4)) Context
 [Var 0;Var 1;Zero;Var 1] [f 12;t;i;f 15] 2 eq_refl (here _ _)) as EI;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4)) Context
 [Var 0;Var 1;Zero;Var 1] [f 12;t;i;f 15] 3 eq_refl (here _ _)) as EU
 end.
 eapply (identity_finish _ (fun z=>up 2 (f z)) (up 2 t) (up 2 i) (up 2 k));
 [apply under;exact PHI|apply under;exact PHP|apply under;exact PHK|exact EI|].
 eapply transitivity;[apply symmetry;exact ET|exact EU].
Defined.
Definition step_branch G f i t k (HI:derives G (conditions f))
 (PAST:derives G (before (property (f 4) (f 5) (f 10) (f 11) (f 12) (f 13) (f 15) (f 14)) i))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) k t))
 (HK:derives G (Le (Add k i) (f 14))) :
 branch ArithmeticHeadPathProgram.step_rule G (f 4) (f 3) (Succ (f 2)) (f 5) (Succ (f 4))
 (ArithmeticHeadPathProgram.query (f 12) t i (f 15))
 (ArithmeticHeadPathProgram.fact (f 10) (f 11) (f 12) t i (f 15)).
Proof.
 pose proof (push 6 (f 4) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;rewrite conditions_rename in PHI;cbn [rename_term] in PHI.
 pose proof (push 6 (f 4) G _ PAST) as PPAST;unfold raise in PPAST;cbn [rename_formula] in PPAST;rewrite before_rename,property_rename in PPAST;cbn [rename_term] in PPAST.
 pose proof (push 6 (f 4) G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite ArithmeticHeadPathProgram.fact_rename in PHP;cbn [rename_term] in PHP.
 pose proof (push 6 (f 4) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term] in PHK.
 unfold branch,raise;rewrite ArithmeticHeadPathProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [f 12;t;i;f 15] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [f 12;t;i;f 15] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [f 12;t;i;f 15] 2 eq_refl (here _ _)) as EI;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4)) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [f 12;t;i;f 15] 3 eq_refl (here _ _)) as EU
 end.
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4))
 (ArithmeticHeadPathProgram.query (f 12) t i (f 15)) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as TAIL;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule (f 3) (Succ (f 2)) (f 5) (Succ (f 4))
 (ArithmeticHeadPathProgram.query (f 12) t i (f 15)) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK
 end.
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|exact EI|apply eq_reflexivity|].
 eapply (advance _ (fun z=>up 6 (f z)) (up 6 t) (Var 2) (up 6 k) (up 6 i) (Var 4) (Var 5));
 [apply under;exact PHI|apply under;exact PPAST|eapply right_equality;[exact EI|apply reflexive]|apply under;exact PHP| | |].
 - eapply ArithmeticFactTransport.transport;[|exact WEAK].
   split;[exact EN|split;[exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact TAIL].
   split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]].
 - eapply left_equality;[apply symmetry,addition;[apply eq_reflexivity|exact EI]|apply under;exact PHK].
Defined.
Definition point_step G f i t k (HI:derives G (conditions f))
 (PAST:derives G (before (property (f 4) (f 5) (f 10) (f 11) (f 12) (f 13) (f 15) (f 14)) i))
 (HF:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) t i (f 15)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) k t))
 (HK:derives G (Le (Add k i) (f 14))) :
 derives G (ArithmeticHeadPathProgram.fact (f 10) (f 11) (f 12) t i (f 15)).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact (source_path G f HI)|exact HF].
 split;[eapply identity_branch;eassumption|split;[eapply step_branch;eassumption|exact tt]].
Defined.
Definition at_step G f i (HI:derives G (conditions f))
 (PAST:derives G (before (property (f 4) (f 5) (f 10) (f 11) (f 12) (f 13) (f 15) (f 14)) i)) :
 derives G (at_code (f 4) (f 5) (f 10) (f 11) (f 12) (f 13) (f 15) (f 14) i).
Proof.
 pose proof (push 2 (f 4) G _ HI) as PHI;unfold raise in PHI;rewrite conditions_rename in PHI.
 pose proof (push 2 (f 4) G _ PAST) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP;cbn [rename_term] in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro.
 eapply (point_step _ (fun z=>up 2 (f z)));[relax PHI|relax PP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_recovered G f (HI:derives G (conditions f)) :
 derives G (All (property (f 4) (f 5) (f 10) (f 11) (f 12) (f 13) (f 15) (f 14))).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite conditions_rename in PHI.
 apply all_intro,imp_intro.
 eapply (at_step _ (fun z=>shift_term (f z)));[apply under;exact PHI|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _
 (past_property (f 4) (f 5) (f 10) (f 11) (f 12) (f 13) (f 15) (f 14))) end;apply here.
Defined.
Definition recover G f t i k (HI:derives G (conditions f))
 (HF:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) t i (f 15)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) k t))
 (HK:derives G (Le (Add k i) (f 14))) :
 derives G (ArithmeticHeadPathProgram.fact (f 10) (f 11) (f 12) t i (f 15)).
Proof. pose proof (all_elim G _ i (all_recovered G f HI)) as HA;rewrite property_inst in HA.
 exact (use_at G (f 4) (f 5) (f 10) (f 11) (f 12) (f 13) (f 15) (f 14) i t k HA HF HP HK). Defined.
Definition inputs (f:nat->term):=And (conditions f)
 (And (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 16) (f 17) (f 15))
 (And (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) (f 18) (f 16)) (Le (Add (f 18) (f 17)) (f 14)))).
Definition output (f:nat->term):=ArithmeticHeadPathProgram.fact (f 10) (f 11) (f 12) (f 16) (f 17) (f 15).
Definition construct G f (HI:derives G (inputs f)) : derives G (output f).
Proof. eapply (recover G f (f 16) (f 17) (f 18));
 [eapply and_left;exact HI|eapply and_left;eapply and_right;exact HI|eapply and_left;do 2 eapply and_right;exact HI|do 3 eapply and_right;exact HI]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 19 (Imp (inputs (fun z=>Var (18-z))) (output (fun z=>Var (18-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 19 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticHeadRecovery.
Print Assumptions ArithmeticHeadRecovery.closed.
