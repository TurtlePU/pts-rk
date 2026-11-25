(** Least normalized typing table induction with actual source-head recovery.
    Each recursive typing premise retains the bounded hypothesis for every
    admissible local worker. Leaves are constructed at the requested frame. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticDiscreteOrder ArithmeticClauseAssignments ArithmeticUniversalBlocks ArithmeticFormulaActions ArithmeticLogicalDeductions ArithmeticDomainDeductions
 ArithmeticPrefixRules ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallArguments ArithmeticCallBounds
 ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticPositiveSyntax
 ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteRelationInduction
 ArithmeticFiniteTableInduction ArithmeticRememberedInvariant ArithmeticRememberedClosure ArithmeticHornClosureLaws
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticRelativeInstanceSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedFamilyClosure ArithmeticFusedTypingClosure ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameInvariant ArithmeticFusedZeroFrameLeaves ArithmeticArgumentPruning ArithmeticFusedZeroTypedApplication
 ArithmeticRelativeHornConstruction ArithmeticHornProofs ArithmeticMembershipInterpretation.
Module ArithmeticFusedZeroFrameInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameInvariant.ArithmeticFusedZeroFrameInvariant
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.


Definition actual:=ArithmeticTypedFamilyClosure.actual ArithmeticFusedZeroFrameInvariant.schema.
Definition actual_rename:=ArithmeticTypedFamilyClosure.actual_rename ArithmeticFusedZeroFrameInvariant.schema.
Definition renamed G F f (M:ready G F):ready (map (rename_formula f) G) (rename_family f F).
Proof. intro r;rewrite <-guard_rename;apply renaming,M. Defined.
Definition pushed n V G F (M:ready G F):ready (context n V G) (up_family n F).
Proof. intro r;unfold up_family;rewrite <-guard_rename;apply (push n V G),M. Defined.
Definition moved G K F (I:incl G K) (M:ready G F):ready K F.
Proof. intro r;eapply weaken;[exact I|apply M]. Defined.
Definition actual_inst:=ArithmeticTypedFamilyClosure.actual_inst ArithmeticFusedZeroFrameInvariant.schema.
Definition actual_equal:=ArithmeticTypedFamilyClosure.actual_equal ArithmeticFusedZeroFrameInvariant.schema.
Definition head:=ArithmeticTypedFamilyClosure.head ArithmeticFusedZeroFrameInvariant.schema.
Local Ltac use_ready H r:=let P:=fresh "guard" in pose proof (H r) as P;relax P.
Local Ltac extend_ready H:=let r:=fresh "requirement" in intro r;use_ready H r.
Definition sort_spec G F k C a i (M:ready G F)
 (T:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C (unary TSort a) (unary TSort (nc 0))))
 (N:derives G (ArithmeticFusedZeroTypedApplication.grade (origin F) a i)):
 derives G (spec F k C (unary TSort a) (unary TSort (nc 0))).
Proof.
 pose proof (pushed 15 (box F) G F M) as PM.
 pose proof (push 15 (box F) G _ T) as PT;unfold raise in PT;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticArgumentPruning.unary_rename in PT.
 pose proof (push 15 (box F) G _ N) as PN;unfold ArithmeticFusedZeroTypedApplication.grade,raise in PN;rewrite fact_rename in PN.
 unfold spec,up;rewrite !ArithmeticArgumentPruning.unary_rename;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (ArithmeticFusedZeroFrameLeaves.sort _ (up_family 15 F) Var _ _ _ (up 15 i));[extend_ready PM|apply under,here|relax PN|relax PT].
Defined.
Definition variable_spec G F k C a i A (M:ready G F)
 (T:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C (unary TVar a) A))
 (N:derives G (ArithmeticFusedZeroTypedApplication.grade (origin F) a i))
 (L:derives G (ArithmeticTypedEnvironmentSyntax.lookup (origin F) C i A)) (I:derives G (Le (Succ i) k)):
 derives G (spec F k C (unary TVar a) A).
Proof.
 pose proof (pushed 15 (box F) G F M) as PM.
 pose proof (push 15 (box F) G _ T) as PT;unfold raise in PT;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in PT.
 pose proof (push 15 (box F) G _ N) as PN;unfold ArithmeticFusedZeroTypedApplication.grade,raise in PN;rewrite fact_rename in PN.
 pose proof (push 15 (box F) G _ L) as PL;unfold raise in PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (push 15 (box F) G _ I) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 unfold spec,up;rewrite ArithmeticArgumentPruning.unary_rename;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (ArithmeticFusedZeroFrameLeaves.variable _ (up_family 15 F) Var _ _ _ (up 15 i));[extend_ready PM|apply under,here|relax PN|relax PT|relax PL|relax PI].
Defined.
Definition other_branch:=ArithmeticTypedFamilyClosure.other_branch ArithmeticFusedZeroFrameInvariant.schema.
Definition sort_branch G F T x (M:ready G F) (A:derives G (actual F x)):
 branch typing_sort G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof.
 pose proof (pushed 4 (normal_bound (origin F)) G F M) as P.
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst.
 apply ArithmeticFusedZeroFrameInvariant.introduce;eapply (sort_spec _ (up_family 4 F) _ _ _ (Var 3));[extend_ready P|exact (head G F T x typing_sort A)|].
 exact (external_premise _ typing_sort (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x 0
 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition variable_branch G F T x (M:ready G F) (A:derives G (actual F x)):
 branch typing_variable G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof.
 pose proof (pushed 5 (normal_bound (origin F)) G F M) as P.
 unfold branch,raise;rewrite renamed_instance,property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst.
 apply ArithmeticFusedZeroFrameInvariant.introduce;eapply (variable_spec _ (up_family 5 F) _ _ _ (Var 3));[extend_ready P|exact (head G F T x typing_variable A)| | |].
 - exact (external_premise _ typing_variable (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x 0
 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)).
 - exact (external_premise _ typing_variable (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x 1
 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)).
 - eapply and_left;exact (tests _ typing_variable (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T (Succ (normal_bound (origin F))) x (here _ _)).
Defined.
Definition simple_branches G F T x (M:ready G F) (A:derives G (actual F x)):
 branches ArithmeticFusedTypingClosure.simple G (normal_bound (origin F)) (syntax_table (origin F)) (Succ (syntax_bound (origin F))) T
 (Succ (normal_bound (origin F))) x (inst x (property F)).
Proof. unfold ArithmeticFusedTypingClosure.simple,ArithmeticFusedTypingClosure.prefix,ArithmeticFusedTypingClosure.suffix,program,all_operations,selected;
 cbn [map concat List.app firstn skipn].
 repeat (split;[first [eapply other_branch;[reflexivity|discriminate]|exact (sort_branch G F T x M A)|exact (variable_branch G F T x M A)]|]);exact tt.
Defined.

Definition leaf_instance:ArithmeticTypedFamilyClosure.leaf_instance ArithmeticFusedZeroFrameInvariant.schema.
Proof.
 exact (ArithmeticTypedFamilyClosure.LeafInstance ArithmeticFusedZeroFrameInvariant.schema
  ready renamed moved (fun G F M=>M origin_model) simple_branches).
Defined.
Definition gate:=ArithmeticTypedFamilyClosure.gate ArithmeticFusedZeroFrameInvariant.schema.
Definition from_critical:=ArithmeticTypedFamilyClosure.from_critical ArithmeticFusedZeroFrameInvariant.schema.
Definition candidate_closed:=ArithmeticTypedFamilyClosure.candidate_closed ArithmeticFusedZeroFrameInvariant.schema leaf_instance.
Definition preservation:=ArithmeticTypedFamilyClosure.preservation ArithmeticFusedZeroFrameInvariant.schema leaf_instance.
Definition typed_spec:=ArithmeticTypedFamilyClosure.typed_spec ArithmeticFusedZeroFrameInvariant.schema.
Definition at_typing:=ArithmeticTypedFamilyClosure.at_typing ArithmeticFusedZeroFrameInvariant.schema leaf_instance.
End ArithmeticFusedZeroFrameInduction.
Print Assumptions ArithmeticFusedZeroFrameInduction.simple_branches.
Print Assumptions ArithmeticFusedZeroFrameInduction.at_typing.
