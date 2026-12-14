(** Internal containment of a second cutoff inside the gap left by a direct offset. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftCoherenceVariables ArithmeticOffsetShiftCoherenceNodes ArithmeticOffsetShiftCoherenceSteps ArithmeticNaturalInjectivity ArithmeticCallCongruence ArithmeticTreeCodes ArithmeticFusedFutureMixedSyntax ArithmeticAdditionAssociativity ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticScopeWeakeningSteps ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticClauseArguments ArithmeticHornProofs ArithmeticHornCases ArithmeticFusedFutureMixedCases.
Module ArithmeticFusedFutureMixedOffsets.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticOffsetShiftCoherenceSyntax.ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations.ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftCoherenceSteps.ArithmeticOffsetShiftCoherenceSteps ArithmeticFusedFutureMixedSyntax.ArithmeticFusedFutureMixedSyntax ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallCongruence.ArithmeticCallCongruence.


Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews.
Local Abbreviation sc P n t:=(fact (syntax_table P) (Succ (offset_bound P)) Scope [n;t]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition ground G P t t' i k d e u v z (eq:derives G (Eq t t')) (h:derives G (edges P t i k d e u v z)):derives G (edges P t' i k d e u v z).
Proof. unfold edges;repeat first [field h|solve [eapply ArithmeticFusedFutureMixedCases.subject;[exact eq|field h]]|apply and_intro]. Defined.
Definition leaf G var P t n i k d e u v z (hp:derives G (conditions P)) (h:derives G (edges P t i k d e u v z)):
 ArithmeticHornCases.branch (leaf_clause var) G (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (invoke Scope [n;t]) (Eq v z).
Proof. pose proof (push 3 (offset_bound P) G _ hp) as hm;unfold raise in hm;rewrite conditions_rename in hm.
 pose proof (push 3 (offset_bound P) G _ h) as hh;unfold raise in hh;rewrite edges_ren in hh.
 unfold ArithmeticHornCases.branch;rewrite leaf_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?J _=>pose proof (ArithmeticClauseArguments.argument J (leaf_clause var) (syntax_table P) (Succ (offset_bound P)) Scope
 [Var 0;unary (leaf_tag var) (Var 1)] [n;t] 1 (leaf_head var) (here _ _)) as eq;
 pose proof (leaf_natural J var (syntax_table P) (Succ (offset_bound P)) (invoke Scope [n;t]) (here _ _)) as gr end.
 rewrite leaf_size in eq;cbn [nth] in eq;destruct var.
 - eapply (ArithmeticFusedFutureMixedCases.var _ (up_parameters 3 P) (up 3 i) (up 3 k) (up 3 d) (up 3 e) (Var 1) (Var 2) (up 3 u));[apply under;exact hm|apply and_intro;[exact gr|eapply ground;[apply symmetry;exact eq|apply under;exact hh]]].
 - eapply (ArithmeticFusedFutureMixedCases.universe _ (up_parameters 3 P) (up 3 i) (up 3 k) (up 3 d) (up 3 e) (Var 1) (up 3 u));[apply under;exact hm|eapply ground;[apply symmetry;exact eq|apply under;exact hh]].
Defined.
Definition binary_step G q P t n i k d e u v z (hp:derives G (conditions P)) (prior:derives G (before (property P) t)) (h:derives G (edges P t i k d e u v z)):
 ArithmeticHornCases.branch (node_clause q) G (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (invoke Scope [n;t]) (Eq v z).
Proof. pose proof (push 3 (offset_bound P) G _ hp) as hm;unfold raise in hm;rewrite conditions_rename in hm.
 pose proof (push 3 (offset_bound P) G _ h) as hh;unfold raise in hh;rewrite edges_ren in hh.
 pose proof (push 3 (offset_bound P) G _ prior) as pp;unfold raise in pp;rewrite before_rename,property_rename in pp.
 unfold ArithmeticHornCases.branch;rewrite ArithmeticScopeClauseViews.node_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?J _=>pose proof (ArithmeticClauseArguments.argument J (node_clause q) (syntax_table P) (Succ (offset_bound P)) Scope
 [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 1 (node_head q) (here _ _)) as eq;
 pose proof (first_scope J q (syntax_table P) (Succ (offset_bound P)) (invoke Scope [n;t]) (here _ _)) as sc1;
 pose proof (second_scope J q (syntax_table P) (Succ (offset_bound P)) (invoke Scope [n;t]) (here _ _)) as sc2 end.
 rewrite ArithmeticScopeClauseViews.node_size in eq;cbn [nth] in eq.
 eapply (ArithmeticFusedFutureMixedCases.node _ q (up_parameters 3 P) (Var 0) (up 3 i) (up 3 k) (up 3 d) (up 3 e) (Var 1) (Var 2) (up 3 u));[apply under;exact hm|].
 unfold ArithmeticFusedFutureMixedCases.node_data;apply and_intro;[eapply prior_value;[apply under;exact pp|eapply right_equality;[exact eq|apply first_bound]]|].
 apply and_intro;[eapply prior_value;[apply under;exact pp|eapply right_equality;[exact eq|apply second_bound]]|].
 apply and_intro;[exact sc1|apply and_intro;[exact sc2|eapply ground;[apply symmetry;exact eq|apply under;exact hh]]].
Defined.
Definition step G P t n i k d e u v z (hp:derives G (conditions P)) (prior:derives G (before (property P) t)) (sc0:derives G (sc P n t)) (h:derives G (edges P t i k d e u v z)):derives G (Eq v z).
Proof. eapply ArithmeticHornCases.checker;[|exact (original_model _ _ hp)|eapply and_left;exact sc0|eapply and_right;exact sc0].
 change (ArithmeticHornCases.branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application] G (offset_bound P) (syntax_table P) (Succ (offset_bound P)) (invoke Scope [n;t]) (Eq v z)).
 split;[exact (leaf G false P t n i k d e u v z hp h)|]. split;[exact (leaf G true P t n i k d e u v z hp h)|].
 split;[exact (binary_step G PiNode P t n i k d e u v z hp prior h)|]. split;[exact (binary_step G LamNode P t n i k d e u v z hp prior h)|]. split;[exact (binary_step G AppNode P t n i k d e u v z hp prior h)|exact tt].
Defined.
Definition at_step G P t (hp:derives G (conditions P)) (prior:derives G (before (property P) t)):derives G (at_code P t).
Proof. pose proof (push 8 (offset_bound P) G _ hp) as hm;unfold raise in hm;rewrite conditions_rename in hm.
 pose proof (push 8 (offset_bound P) G _ prior) as pp;unfold raise in pp;rewrite before_rename,property_rename in pp.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;eapply step;[relax hm|relax pp|apply under,here|apply here].
Defined.
Definition all G P (hp:derives G (conditions P)):derives G (All (property P)).
Proof. apply course_of_values;[apply at_bounded|]. pose proof (renaming _ _ Datatypes.S hp) as hm;rewrite conditions_rename in hm.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact hm|]. match goal with |-derives ?J _=>refine (eq_rect _ (fun A=>derives J A) _ _ (past_property P)) end;apply here. Defined.
Definition compare G P t n i k d e u v z (hp:derives G (conditions P)) (sc0:derives G (sc P n t)) (h:derives G (edges P t i k d e u v z)):derives G (Eq v z).
Proof. pose proof (all_elim G _ t (all G P hp)) as a;rewrite property_inst in a;exact (use_at _ _ _ _ _ _ _ _ _ _ _ a sc0 h). Defined.
End ArithmeticFusedFutureMixedOffsets.
Print Assumptions ArithmeticFusedFutureMixedOffsets.compare.
