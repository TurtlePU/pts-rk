(** Full bounded source-code induction proves functionality of structural raw replacement. The only premises are the genuine original model, genuine raw model and the two accepted replacement facts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementFunctionSyntax ArithmeticRawReplacementFunctionLeaves ArithmeticRawReplacementFunctionNodes ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticRawReplacementFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram ArithmeticRawReplacementFunctionSyntax.ArithmeticRawReplacementFunctionSyntax ArithmeticRawReplacementFunctionLeaves.ArithmeticRawReplacementFunctionLeaves ArithmeticRawReplacementFunctionNodes.ArithmeticRawReplacementFunctionNodes ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition sort_case G  B W R T n E t u v
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) t))
 (HK:derives G (fact T (Succ W) Replace [n;E;t;v])) :
 branch (sort_rule) G W R (Succ B) T (Succ W) (query Replace [n;E;t;u]) (Eq u v).
Proof.
 pose proof (push 3 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 3 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 3 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map] in PK.
 unfold branch;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (sort_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (sort_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (sort_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (sort_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 3 eq_refl (here _ _)) as EU end.
 match goal with |-derives ?C _=>
 assert (HI:derives C (fact (up 3 T) (Succ (up 3 W)) Replace [Var 0;Var 1;unary TSort (Var 2);up 3 v])) by
 (eapply (ArithmeticFactTransport.transport _ _ _ (slot Replace) [up 3 n;up 3 E;up 3 t;up 3 v]);[|apply under;exact PK];split;[apply symmetry;exact EN|split;[apply symmetry;exact EE|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]]) end.
 eapply transitivity;[apply symmetry;exact EU|].
 eapply sort_value;[apply under;exact PM|exact HI].
Defined.
Definition variable_case G  B W R T n E t u v
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) t))
 (HK:derives G (fact T (Succ W) Replace [n;E;t;v])) :
 branch (variable_rule) G W R (Succ B) T (Succ W) (query Replace [n;E;t;u]) (Eq u v).
Proof.
 pose proof (push 5 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 5 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map] in PK.
 unfold branch;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (variable_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (variable_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (variable_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (variable_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (variable_rule) R (Succ B) T (Succ W) (query Replace [n;E;t;u]) 0 (slot Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as H0;
 pose proof (external_premise C (variable_rule) R (Succ B) T (Succ W) (query Replace [n;E;t;u]) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as X0 end.
 match goal with |-derives ?C _=>
 assert (HI:derives C (fact (up 5 T) (Succ (up 5 W)) Replace [Var 0;Var 1;unary TVar (Var 2);up 5 v])) by
 (eapply (ArithmeticFactTransport.transport _ _ _ (slot Replace) [up 5 n;up 5 E;up 5 t;up 5 v]);[|apply under;exact PK];split;[apply symmetry;exact EN|split;[apply symmetry;exact EE|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]]) end.
 eapply transitivity;[apply symmetry;exact EU|].
 eapply variable_value;[apply under;exact PR|apply under;exact PM|exact X0|exact H0|exact HI].
Defined.
Definition binder_case G lam B W R T n E t u v
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) t))
 (HK:derives G (fact T (Succ W) Replace [n;E;t;v])) :
 branch (binder_rule lam) G W R (Succ B) T (Succ W) (query Replace [n;E;t;u]) (Eq u v).
Proof.
 pose proof (push 7 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 7 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 7 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map] in PK.
 unfold branch;rewrite binder_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (binder_rule lam) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (binder_rule lam) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (binder_rule lam) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [n;E;t;u] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (binder_rule lam) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);binary (binder_tag lam) (Var 4) (Var 5)] [n;E;t;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (binder_rule lam) R (Succ B) T (Succ W) (query Replace [n;E;t;u]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as H0;
 pose proof (recursive_premise C (binder_rule lam) R (Succ B) T (Succ W) (query Replace [n;E;t;u]) 1 (slot Map) [Var 1;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as H1;
 pose proof (recursive_premise C (binder_rule lam) R (Succ B) T (Succ W) (query Replace [n;E;t;u]) 2 (slot Replace) [Succ (Var 0);binary GExtend (Var 6) (unary TVar (nc 0));Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as H2 end.
 rewrite binder_size in EN,EE,ET,EU,H0,H1,H2.
 match goal with |-derives ?C _=>
 assert (HI:derives C (fact (up 7 T) (Succ (up 7 W)) Replace [Var 0;Var 1;binary (binder_tag lam) (Var 2) (Var 3);up 7 v])) by
 (eapply (ArithmeticFactTransport.transport _ _ _ (slot Replace) [up 7 n;up 7 E;up 7 t;up 7 v]);[|apply under;exact PK];split;[apply symmetry;exact EN|split;[apply symmetry;exact EE|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]]);
 assert (IA:derives C (at_code (up 7 W) (up 7 T) (Var 2))) by
 (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply first_bound]]);
 assert (IB:derives C (at_code (up 7 W) (up 7 T) (Var 3))) by
 (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply second_bound]]) end.
 eapply transitivity;[apply symmetry;exact EU|].
 eapply binder_value;[apply under;exact PR|apply under;exact PM|exact IA|exact IB|exact H0|exact H1|exact H2|exact HI].
Defined.
Definition application_case G  B W R T n E t u v
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) t))
 (HK:derives G (fact T (Succ W) Replace [n;E;t;v])) :
 branch (application_rule) G W R (Succ B) T (Succ W) (query Replace [n;E;t;u]) (Eq u v).
Proof.
 pose proof (push 6 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 6 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 6 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 6 W G _ HK) as PK;unfold raise in PK;rewrite fact_rename in PK;cbn [map] in PK.
 unfold branch;unfold raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C (application_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C (application_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument C (application_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C (application_rule) R (Succ B) T (Succ W) (slot Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (application_rule) R (Succ B) T (Succ W) (query Replace [n;E;t;u]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as H0;
 pose proof (recursive_premise C (application_rule) R (Succ B) T (Succ W) (query Replace [n;E;t;u]) 1 (slot Replace) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as H1 end.
 match goal with |-derives ?C _=>
 assert (HI:derives C (fact (up 6 T) (Succ (up 6 W)) Replace [Var 0;Var 1;binary TApp (Var 2) (Var 3);up 6 v])) by
 (eapply (ArithmeticFactTransport.transport _ _ _ (slot Replace) [up 6 n;up 6 E;up 6 t;up 6 v]);[|apply under;exact PK];split;[apply symmetry;exact EN|split;[apply symmetry;exact EE|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]]);
 assert (IA:derives C (at_code (up 6 W) (up 6 T) (Var 2))) by
 (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply first_bound]]);
 assert (IB:derives C (at_code (up 6 W) (up 6 T) (Var 3))) by
 (eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ET|apply second_bound]]) end.
 eapply transitivity;[apply symmetry;exact EU|].
 eapply application_value;[apply under;exact PM|exact IA|exact IB|exact H0|exact H1|exact HI].
Defined.
Definition point_step G B W R T n E t u v
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) t))
 (HF:derives G (fact T (Succ W) Replace [n;E;t;u]))
 (HK:derives G (fact T (Succ W) Replace [n;E;t;v])) : derives G (Eq u v).
Proof.
 eapply (ArithmeticRawReplacementProgram.cases G Replace W R (Succ B) T (Succ W) [n;E;t;u] (Eq u v));[|exact HM|exact HF].
 split;[eapply sort_case;[exact MR|exact HM|exact HP|exact HK]|].
 split;[eapply variable_case;[exact MR|exact HM|exact HP|exact HK]|].
 split;[eapply (binder_case _ false);[exact MR|exact HM|exact HP|exact HK]|].
 split;[eapply (binder_case _ true);[exact MR|exact HM|exact HP|exact HK]|].
 split;[eapply application_case;[exact MR|exact HM|exact HP|exact HK]|exact tt].
Defined.
Definition at_step G B W R T t
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HP:derives G (before (property W T) t)) : derives G (at_code W T t).
Proof.
 pose proof (push 4 W G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply point_step;[relax PR|relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_unique G B W R T
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W))) : derives G (All (property W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PR|relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property W T)) end.
 apply here.
Defined.
Definition replacement_unique G B W R T n E t u v
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (HM:derives G (model W R (Succ B) T (Succ W)))
 (HF:derives G (fact T (Succ W) Replace [n;E;t;u]))
 (HK:derives G (fact T (Succ W) Replace [n;E;t;v])) : derives G (Eq u v).
Proof.
 pose proof (all_elim G _ t (all_unique G B W R T MR HM)) as D;rewrite property_inst in D.
 exact (at_unique G W T t n E u v D HF HK).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 9
 (Imp (ArithmeticCheckerFacts.model (Var 8) (Var 6) (Succ (Var 8)))
 (Imp (model (Var 7) (Var 6) (Succ (Var 8)) (Var 5) (Succ (Var 7)))
 (Imp (fact (Var 5) (Succ (Var 7)) Replace [Var 4;Var 3;Var 2;Var 1])
 (Imp (fact (Var 5) (Succ (Var 7)) Replace [Var 4;Var 3;Var 2;Var 0]) (Eq (Var 1) (Var 0)))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 9 apply all_intro;do 4 apply imp_intro.
 eapply (replacement_unique _ (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.

End ArithmeticRawReplacementFunctionality.
