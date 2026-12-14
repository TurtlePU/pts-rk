(** Construction and inversion of bounded structural counts in environments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
Module ArithmeticEnvironmentNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Lemma extension_size : local_count (body extension_rule)=4.
Proof. reflexivity. Qed.
Definition fact_equal G Y A B E F (EQ:derives G (Eq E F)) (HF:derives G (fact Y A B E)) : derives G (fact Y A B F).
Proof. eapply ArithmeticFactTransport.transport;[|exact HF];split;[apply eq_reflexivity|split;[exact EQ|exact tt]]. Defined.
Definition bound_equal G Y A B D E (EQ:derives G (Eq B D)) (HF:derives G (fact Y A B E)) : derives G (fact Y A D E).
Proof. eapply ArithmeticFactTransport.transport;[|exact HF];split;[exact EQ|split;[apply eq_reflexivity|exact tt]]. Defined.
Definition empty G Y C H A B (HM:derives G (model Y C H A))
 (HB:derives G (Le (query B (atom GEmpty)) Y)) : derives G (fact Y A B (atom GEmpty)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program empty_rule 0 Y H (Succ C) A (Succ Y) (fun _=>B));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact HB].
 intros [|z] Hz;try (cbn in Hz;exfalso;lia).
 eapply transitive;[exact (call_field G Context [B;atom GEmpty] 0)|exact HB].
Defined.
Definition extension G Y C H A B E t s (HM:derives G (model Y C H A))
 (HP:derives G (fact Y A B E))
 (HC:derives G (ArithmeticTermNodesProgram.fact C H t s)) (HS:derives G (Le s B))
 (HB:derives G (Le (query B (binary GExtend E t)) Y)) : derives G (fact Y A B (binary GExtend E t)).
Proof.
 assert (BB:derives G (Le B Y)) by (eapply transitive;[exact (call_field G Context [B;binary GExtend E t] 0)|exact HB]).
 eapply (ArithmeticRelativeHornConstruction.instance G program extension_rule 1 Y H (Succ C) A (Succ Y)
 (fun z=>match z with 0=>B|1=>E|2=>t|_=>s end));
 [reflexivity|exact HM| |apply eq_reflexivity| | | |apply successor_monotone;exact HB].
 - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
   + exact BB.
   + eapply transitive;[apply forget_successor,first_bound|].
     eapply transitive;[exact (call_field G Context [B;binary GExtend E t] 1)|exact HB].
   + eapply transitive;[apply forget_successor,second_bound|].
     eapply transitive;[exact (call_field G Context [B;binary GExtend E t] 1)|exact HB].
   + eapply transitive;[exact HS|exact BB].
 - change (derives G (And (Le s B) (Eq Zero Zero)));apply and_intro;[exact HS|apply eq_reflexivity].
 - change (derives G (And (inst (query B E) (predicate A (Succ Y))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
 - change (derives G (And (inst (invoke Context [t;s]) (predicate H (Succ C))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HC|apply eq_reflexivity].
Defined.
Definition extend_entry G Y C H A B E t (HM:derives G (model Y C H A))
 (HP:derives G (fact Y A B E))
 (HE:derives G (ArithmeticBoundedTermNodes.entry C H B t))
 (HB:derives G (Le (query B (binary GExtend E t)) Y)) : derives G (fact Y A B (binary GExtend E t)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite fact_rename in PP.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula] in PB;rewrite query_rename,binary_rename in PB.
 eapply ex_elim;[exact HE|];unfold shift_formula;rewrite fact_rename,binary_rename.
 eapply extension;[relax PM|relax PP|eapply and_right;apply here|eapply and_left;apply here|relax PB].
Defined.
Definition result Y C H A B E t:=And (fact Y A B E) (ArithmeticBoundedTermNodes.entry C H B t).
Lemma result_rename Y C H A B E t f : rename_formula f (result Y C H A B E t)=
 result (rename_term f Y) (rename_term f C) (rename_term f H) (rename_term f A)
 (rename_term f B) (rename_term f E) (rename_term f t).
Proof. unfold result;cbn [rename_formula];rewrite fact_rename,ArithmeticBoundedTermNodes.entry_rename;reflexivity. Qed.
Definition empty_case G Y C H A B E t P :
 branch empty_rule G Y H (Succ C) A (Succ Y) (query B (binary GExtend E t)) P.
Proof.
 unfold branch;apply false_elim.
 match goal with |-derives ?G _=>pose proof (argument G empty_rule H (Succ C) A (Succ Y) Context
 [Var 0;atom GEmpty] [B;binary GExtend E t] 1 eq_refl (here _ _)) as EQ end.
 cbn [nth] in EQ;unfold up in EQ;rewrite binary_rename in EQ.
 eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|apply symmetry;exact EQ].
Defined.
Definition extension_case G Y C H A B E t :
 branch extension_rule G Y H (Succ C) A (Succ Y) (query B (binary GExtend E t)) (result Y C H A B E t).
Proof.
 unfold branch,raise;rewrite extension_size,result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G extension_rule H (Succ C) A (Succ Y) Context [Var 0;binary GExtend (Var 1) (Var 2)] [B;binary GExtend E t] 0 eq_refl (here _ _)) as EB;
 pose proof (argument G extension_rule H (Succ C) A (Succ Y) Context [Var 0;binary GExtend (Var 1) (Var 2)] [B;binary GExtend E t] 1 eq_refl (here _ _)) as EE;
 pose proof (recursive_premise G extension_rule H (Succ C) A (Succ Y) (query B (binary GExtend E t))
 0 Context [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HP;
 pose proof (external_premise G extension_rule H (Succ C) A (Succ Y) (query B (binary GExtend E t))
 0 Context [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
 pose proof (tests G extension_rule H (Succ C) A (Succ Y) (query B (binary GExtend E t)) (here _ _)) as HG end.
 rewrite extension_size in EB,EE,HP,HC;cbn [nth] in EB,EE;unfold up in EE;rewrite binary_rename in EE.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact HP];split;[exact EB|split;[eapply binary_first;exact EE|exact tt]].
 - eapply ArithmeticBoundedTermNodes.introduce.
   + eapply right_equality;[exact EB|eapply and_left;exact HG].
   + eapply ArithmeticTermNodesBounds.transport;[eapply binary_second;exact EE|apply eq_reflexivity|exact HC].
Defined.
Definition extension_view G Y C H A B E t (HM:derives G (model Y C H A))
 (HF:derives G (fact Y A B (binary GExtend E t))) : derives G (result Y C H A B E t).
Proof. eapply cases;[|exact HM|exact HF];split;[apply empty_case|split;[apply extension_case|exact tt]]. Defined.
End ArithmeticEnvironmentNodes.
