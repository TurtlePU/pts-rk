(** Actual term codes from the finite sort-support and node-count graphs.
    Binder depth pays for variable indices. Sort payloads are read independently
    of their node count, and both original child codes are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseArguments ArithmeticHornCases ArithmeticArgumentPruning ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews
 ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticFactTransport
 ArithmeticOriginalModelExistence ArithmeticVariableShiftBounds ArithmeticVariableListBounds ArithmeticNaturalModelRecovery ArithmeticRawExponentBudget ArithmeticTreeCodes
 ArithmeticTermNodesPositive ArithmeticTermNodesProgram ArithmeticTermNodesViews ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortViews
 ArithmeticTermNodesBounds ArithmeticWorkerBodySortCodeSyntax ArithmeticAdditionCancellation ArithmeticScopeSerializationSteps.
Module ArithmeticWorkerBodySortCode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticHornCases.ArithmeticHornCases
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticScopeConstructors.ArithmeticScopeConstructors
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticWorkerBodySortCodeSyntax.ArithmeticWorkerBodySortCodeSyntax.

Definition natural G S R K i a (M:derives G (ArithmeticCheckerFacts.model S R (Succ S))) (iK:derives G (Le i K))
 (F:derives G (fact R (Succ S) Natural [a;i])) : derives G (ArithmeticPairEnvelope.envelope (ArithmeticNumericEnvelopes.ambient K) a).
Proof.
 pose (w:=ArithmeticVariableListBounds.limit K).
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticCheckerFacts.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S iK) as PK;cbn [rename_formula] in PK.
 pose proof (renaming _ _ Datatypes.S F) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G w (Succ w))|].
 unfold shift_formula;rewrite ArithmeticCallEnvelope.envelope_rename,ArithmeticNaturalTotality.ambient_rename.
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticNumericSlack.ambient_monotone;relax PK|].
 eapply (ArithmeticVariableShiftBounds.natural_envelope _ (shift_term K) (shift_term w) (Var 0));
 [eapply and_right;apply here|unfold shift_term,w;rewrite ArithmeticVariableListBounds.limit_rename;apply reflexive|relax PK|].
 eapply ArithmeticNaturalModelRecovery.recover;[relax PM|eapply and_right;apply here| |relax PF].
 unfold shift_term,w;rewrite ArithmeticVariableListBounds.limit_rename;apply ArithmeticVariableListBounds.numeric_capacity;relax PK.
Defined.

Definition leaf_result G variable K s a (positive:derives G (Le (Succ Zero) s))
 (payload:derives G (ArithmeticPairEnvelope.envelope (ArithmeticNumericEnvelopes.ambient K) a)) :
 derives G (result K s (unary (leaf_tag variable) a)).
Proof.
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticRawExponentBudget.variable_budget;exact positive|].
 apply ArithmeticPairEnvelope.pair_envelope;[|exact payload].
 apply ArithmeticCallEnvelope.small_literal;[destruct variable;cbn [leaf_tag ArithmeticTreeCodes.tag_number];lia|apply ArithmeticNumericEnvelopes.ambient_small].
Defined.

Definition leaf_step G variable S R C H V T K t n s (M:derives G (model S R C H V T))
 (N:derives G (ArithmeticTermNodesProgram.fact C H t s)) (U:derives G (ArithmeticWorkerBodySortSupport.fact V T K t))
 (BK:derives G (Le (Add n s) K)) : branch (leaf_clause variable) G S R (Succ S) (invoke Scope [n;t]) (result K s t).
Proof.
 pose proof (push 3 S G _ M) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 S G _ U) as PU;unfold raise in PU;rewrite ArithmeticWorkerBodySortSupport.fact_rename in PU.
 pose proof (push 3 S G _ BK) as PB;unfold raise in PB;cbn [rename_formula rename_term] in PB.
 pose proof (push 3 S G _ (ArithmeticTermNodesPositive.positive _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ M)) N)) as PP;unfold raise in PP;cbn [rename_formula rename_term] in PP.
 unfold branch;rewrite leaf_size;unfold raise,result;rewrite ArithmeticRawExponentBudget.result_rename.
 match goal with |-derives ?J _=>
 pose proof (argument J (leaf_clause variable) R (Succ S) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 0 (leaf_head variable) (here _ _)) as EN;
 pose proof (argument J (leaf_clause variable) R (Succ S) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [n;t] 1 (leaf_head variable) (here _ _)) as ET;
 pose proof (leaf_natural J variable R (Succ S) (invoke Scope [n;t]) (here _ _)) as numeric;
 pose proof (leaf_guard J variable R (Succ S) (invoke Scope [n;t]) (here _ _)) as test end.
 rewrite leaf_size in EN,ET;cbn [nth] in EN,ET.
 eapply ArithmeticRawExponentBudget.result_equal;[apply eq_reflexivity|exact ET|].
 eapply leaf_result;[relax PP|]. destruct variable.
 - eapply natural;[eapply and_left;relax PM| |exact numeric].
   eapply transitive;[apply forget_successor;exact test|].
   eapply left_equality;[apply symmetry;exact EN|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|relax PB].
 - eapply ArithmeticRawExponentBudget.code_smaller;[|apply ArithmeticNumericEnvelopes.value_envelope].
   eapply (ArithmeticWorkerBodySortViews.sort_bound _ (up 3 V) (up 3 T));[eapply and_right;eapply and_right;relax PM|].
   eapply ArithmeticFactTransport.transport;[|relax PU]. split;[apply eq_reflexivity|split;[apply symmetry;exact ET|exact tt]].
Defined.
Definition joined G q S R C H V T K n a b s i j
 (left:derives G (at_code S R C H V T K a)) (right:derives G (at_code S R C H V T K b))
 (ls:derives G (fact R (Succ S) Scope [n;a])) (rs:derives G (fact R (Succ S) Scope [next q n;b]))
 (lu:derives G (ArithmeticWorkerBodySortSupport.fact V T K a)) (ru:derives G (ArithmeticWorkerBodySortSupport.fact V T K b))
 (BK:derives G (Le (Add n s) K)) (pt:derives G (ArithmeticTermNodesViews.point C H s a b i j)) :
 derives G (result K s (binary (tag q) a b)).
Proof.
 pose proof (and_left _ _ _ pt) as EQ.
 eapply ArithmeticRawExponentBudget.result_equal;[apply symmetry;exact EQ|apply eq_reflexivity|].
 apply ArithmeticRawExponentBudget.binary.
 - eapply use;[exact left|exact ls|exact (and_left _ _ _ (and_right _ _ _ pt))|exact lu|].
   eapply transitive;[apply ArithmeticRawExponentBudget.child_first|eapply left_equality;[apply addition_right;exact EQ|exact BK]].
 - eapply use;[exact right|exact rs|exact (and_right _ _ _ (and_right _ _ _ pt))|exact ru|].
   eapply transitive;[apply ArithmeticRawExponentBudget.child_second|eapply left_equality;[apply addition_right;exact EQ|exact BK]].
Defined.
Definition node_case G q S R C H V T K n a b s (M:derives G (model S R C H V T))
 (left:derives G (at_code S R C H V T K a)) (right:derives G (at_code S R C H V T K b))
 (ls:derives G (fact R (Succ S) Scope [n;a])) (rs:derives G (fact R (Succ S) Scope [next q n;b]))
 (support:derives G (ArithmeticWorkerBodySortSupport.fact V T K (binary (tag q) a b)))
 (N:derives G (ArithmeticTermNodesProgram.fact C H (binary (tag q) a b) s))
 (BK:derives G (Le (Add n s) K)) : derives G (result K s (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticWorkerBodySortViews.children _ q _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ M)) support) as both.
 pose proof (ArithmeticTermNodesViews.node_view _ q _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ M)) N) as view.
 pose proof (push 2 C G _ left) as PL;unfold raise in PL;rewrite at_rename in PL.
 pose proof (push 2 C G _ right) as PR;unfold raise in PR;rewrite at_rename in PR.
 pose proof (push 2 C G _ ls) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (push 2 C G _ rs) as PT;unfold raise in PT;rewrite fact_rename in PT;cbn [map rename_term] in PT;rewrite next_rename in PT.
 pose proof (push 2 C G _ both) as PU;unfold raise in PU;cbn [rename_formula] in PU;rewrite !ArithmeticWorkerBodySortSupport.fact_rename in PU.
 pose proof (push 2 C G _ BK) as PB;unfold raise in PB;cbn [rename_formula rename_term] in PB.
 unfold ArithmeticTermNodesViews.view in view;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view].
 unfold raise,result;rewrite ArithmeticRawExponentBudget.result_rename,binary_rename.
 eapply (joined _ q _ _ _ _ _ _ _ _ _ _ _ (Var 1) (Var 0));[relax PL|relax PR|relax PS|relax PT|eapply and_left;relax PU|eapply and_right;relax PU|relax PB|apply here].
Defined.
Definition node_step G q S R C H V T K t n s (M:derives G (model S R C H V T))
 (I:derives G (before (property S R C H V T K) t))
 (N:derives G (ArithmeticTermNodesProgram.fact C H t s)) (U:derives G (ArithmeticWorkerBodySortSupport.fact V T K t))
 (BK:derives G (Le (Add n s) K)) : branch (node_clause q) G S R (Succ S) (invoke Scope [n;t]) (result K s t).
Proof.
 pose proof (push 3 S G _ M) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 S G _ I) as PI;unfold raise in PI;rewrite before_rename,property_rename in PI.
 pose proof (push 3 S G _ N) as PN;unfold raise in PN;rewrite ArithmeticTermNodesProgram.fact_rename in PN.
 pose proof (push 3 S G _ U) as PU;unfold raise in PU;rewrite ArithmeticWorkerBodySortSupport.fact_rename in PU.
 pose proof (push 3 S G _ BK) as PB;unfold raise in PB;cbn [rename_formula rename_term] in PB.
 unfold branch;rewrite node_size;unfold raise,result;rewrite ArithmeticRawExponentBudget.result_rename.
 match goal with |-derives ?J _=>
 pose proof (argument J (node_clause q) R (Succ S) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 0 (node_head q) (here _ _)) as EN;
 pose proof (argument J (node_clause q) R (Succ S) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [n;t] 1 (node_head q) (here _ _)) as ET;
 pose proof (first_scope J q R (Succ S) _ (here _ _)) as FA;
 pose proof (second_scope J q R (Succ S) _ (here _ _)) as FB end.
 rewrite node_size in EN,ET;cbn [nth] in EN,ET.
 eapply ArithmeticRawExponentBudget.result_equal;[apply eq_reflexivity|exact ET|].
 eapply (node_case _ q _ _ _ _ _ _ _ (Var 0));[relax PM| | |exact FA|exact FB| | |].
 - eapply child;[relax PI|eapply right_equality;[exact ET|apply first_bound]].
 - eapply child;[relax PI|eapply right_equality;[exact ET|apply second_bound]].
 - eapply ArithmeticFactTransport.transport;[|relax PU]. split;[apply eq_reflexivity|split;[apply symmetry;exact ET|exact tt]].
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact ET|apply eq_reflexivity|relax PN].
 - eapply left_equality;[apply addition_left,symmetry;exact EN|relax PB].
Defined.
Definition point_step G S R C H V T K t n s (M:derives G (model S R C H V T))
 (I:derives G (before (property S R C H V T K) t)) (sc:derives G (fact R (Succ S) Scope [n;t]))
 (N:derives G (ArithmeticTermNodesProgram.fact C H t s)) (U:derives G (ArithmeticWorkerBodySortSupport.fact V T K t))
 (BK:derives G (Le (Add n s) K)) : derives G (result K s t).
Proof.
 eapply checker;[|exact (and_left _ _ _ M)|eapply and_left;exact sc|eapply and_right;exact sc].
 change (branches [scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application]
     G S R (Succ S) (invoke Scope [n;t]) (result K s t)).
 split;[exact (leaf_step _ false _ _ _ _ _ _ _ _ _ _ M N U BK)|].
 split;[exact (leaf_step _ true _ _ _ _ _ _ _ _ _ _ M N U BK)|].
 split;[exact (node_step _ PiNode _ _ _ _ _ _ _ _ _ _ M I N U BK)|].
 split;[exact (node_step _ LamNode _ _ _ _ _ _ _ _ _ _ M I N U BK)|].
 split;[exact (node_step _ AppNode _ _ _ _ _ _ _ _ _ _ M I N U BK)|exact tt].
Defined.
Definition at_step G S R C H V T K t (M:derives G (model S R C H V T))
 (I:derives G (before (property S R C H V T K) t)) : derives G (at_code S R C H V T K t).
Proof.
 pose proof (push 2 (Add S C) G _ M) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 2 (Add S C) G _ I) as PI;unfold raise in PI;rewrite before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro;eapply point_step;
 [relax PM|relax PI|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition bound G S R C H V T K t n s (M:derives G (model S R C H V T))
 (sc:derives G (fact R (Succ S) Scope [n;t])) (N:derives G (ArithmeticTermNodesProgram.fact C H t s))
 (U:derives G (ArithmeticWorkerBodySortSupport.fact V T K t)) (BK:derives G (Le (Add n s) K)) : derives G (result K s t).
Proof.
 assert (all:derives G (All (property S R C H V T K))).
 { apply ArithmeticStrongInduction.course_of_values;[apply at_bounded|].
   pose proof (renaming _ _ Datatypes.S M) as PM;rewrite model_rename in PM.
   apply all_intro,imp_intro;eapply at_step;[relax PM|rewrite <-past_property;apply here]. }
 pose proof (all_elim _ _ t all) as X;rewrite property_inst in X;exact (use _ _ _ _ _ _ _ _ _ _ _ X sc N U BK).
Defined.
End ArithmeticWorkerBodySortCode.
Print Assumptions ArithmeticWorkerBodySortCode.bound.
