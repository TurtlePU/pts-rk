(** Every original worker clause closes the bounded constructive candidate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionInvariant ArithmeticWorkerConstructionRules.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticWorkerTransportNeutral ArithmeticWorkerConstructionSource.
Module ArithmeticWorkerConstructionBranches.
Import ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticWorkerTransportNeutral.ArithmeticWorkerTransportNeutral ArithmeticWorkerConstructionSource.ArithmeticWorkerConstructionSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionInvariant.ArithmeticWorkerConstructionInvariant ArithmeticWorkerConstructionRules.ArithmeticWorkerConstructionRules.
Definition sort_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch replace_sort G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 4 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 4 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 4 (worker_bound P) G _ HB) as PB.
  pose proof (push 4 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix replace_sort (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 4 (worker_bound P) G) (raise 4 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply replace_intro.
  eapply (sort_result _ (up_parameters 4 P) (Var 0) (Var 1) (Var 2) (Var 3)).
  - apply under;exact PM.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
  - exact (external_premise _ replace_sort (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 0 Scope [Var 1;unary TSort (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition variable_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch replace_variable G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 6 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 6 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 6 (worker_bound P) G _ HB) as PB.
  pose proof (push 6 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix replace_variable (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 6 (worker_bound P) G) (raise 6 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply replace_intro.
  eapply (variable_result _ (up_parameters 6 P) (up 6 Q) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)).
  - apply under;exact PM.
  - apply under;exact PR.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
  - exact (external_premise _ replace_variable (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ replace_variable (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 0 (slot EnvGet) [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition product_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch (replace_binder TPi) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 8 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 8 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 8 (worker_bound P) G _ HB) as PB.
  pose proof (push 8 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix (replace_binder TPi) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 8 (worker_bound P) G) (raise 8 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply replace_intro.
  eapply (binder_result _ (up_parameters 8 P) (up 8 Q) false (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7)).
  - apply under;exact PM.
  - apply under;exact PR.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
  - exact (recursive_premise _ (replace_binder TPi) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ (replace_binder TPi) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ (replace_binder TPi) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 2 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition lambda_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch (replace_binder TLam) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 8 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 8 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 8 (worker_bound P) G _ HB) as PB.
  pose proof (push 8 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix (replace_binder TLam) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 8 (worker_bound P) G) (raise 8 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply replace_intro.
  eapply (binder_result _ (up_parameters 8 P) (up 8 Q) true (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7)).
  - apply under;exact PM.
  - apply under;exact PR.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
  - exact (recursive_premise _ (replace_binder TLam) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ (replace_binder TLam) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ (replace_binder TLam) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 2 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition application_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch replace_application G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 8 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 8 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 8 (worker_bound P) G _ HB) as PB.
  pose proof (push 8 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix replace_application (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 8 (worker_bound P) G) (raise 8 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply replace_intro.
  eapply (application_result _ (up_parameters 8 P) (up 8 Q) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7)).
  - apply under;exact PM.
  - apply under;exact PR.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
  - exact (recursive_premise _ replace_application (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ replace_application (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 1 (slot Replace) [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ replace_application (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 2 (slot Apply) [Var 0;Var 1;Var 5;Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition apply_sort_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch (apply_leaf TSort) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 4 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 4 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 4 (worker_bound P) G _ HB) as PB.
  pose proof (push 4 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix (apply_leaf TSort) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 4 (worker_bound P) G) (raise 4 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply apply_intro.
  eapply (neutral_result _ (up_parameters 4 P) SortHead (Var 0) (Var 1) (Var 2) (Var 3)).
  - apply under;exact PM.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
Defined.
Definition apply_variable_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch (apply_leaf TVar) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 4 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 4 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 4 (worker_bound P) G _ HB) as PB.
  pose proof (push 4 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix (apply_leaf TVar) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 4 (worker_bound P) G) (raise 4 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply apply_intro.
  eapply (neutral_result _ (up_parameters 4 P) VariableHead (Var 0) (Var 1) (Var 2) (Var 3)).
  - apply under;exact PM.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
Defined.
Definition apply_product_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch (apply_node TPi) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 5 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 5 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 5 (worker_bound P) G _ HB) as PB.
  pose proof (push 5 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix (apply_node TPi) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 5 (worker_bound P) G) (raise 5 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply apply_intro.
  eapply (neutral_result _ (up_parameters 5 P) ProductHead (Var 0) (Var 1) (pair_term (Var 2) (Var 3)) (Var 4)).
  - apply under;exact PM.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
Defined.
Definition apply_application_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch (apply_node TApp) G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 5 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 5 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 5 (worker_bound P) G _ HB) as PB.
  pose proof (push 5 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix (apply_node TApp) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 5 (worker_bound P) G) (raise 5 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply apply_intro.
  eapply (neutral_result _ (up_parameters 5 P) ApplicationHead (Var 0) (Var 1) (pair_term (Var 2) (Var 3)) (Var 4)).
  - apply under;exact PM.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
Defined.
Definition beta_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch apply_beta G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 6 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 6 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 6 (worker_bound P) G _ HB) as PB.
  pose proof (push 6 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix apply_beta (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 6 (worker_bound P) G) (raise 6 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply apply_intro.
  eapply (beta_result _ (up_parameters 6 P) (up 6 Q) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)).
  - apply under;exact PM.
  - apply under;exact PR.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
  - exact (recursive_premise _ apply_beta (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 0 (slot SubstituteForm) [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition substitution_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branch substitute_form G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  pose proof (push 7 (worker_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 7 (worker_bound P) G _ HR) as PR;unfold raise in PR;rewrite candidate_rename in PR.
  pose proof (push 7 (worker_bound P) G _ HB) as PB.
  pose proof (push 7 (worker_bound P) G _ HO) as PO;unfold raise in PO;rewrite member_rename in PO.
  unfold branch;change (derives (matrix substitute_form (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x::context 7 (worker_bound P) G) (raise 7 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply substitute_intro.
  eapply (substitution_result _ (up_parameters 7 P) (up 7 Q) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6)).
  - apply under;exact PM.
  - apply under;exact PR.
  - eapply source_head;[eapply and_left;apply here|apply under;exact PB|apply under;exact PO].
  - exact (recursive_premise _ substitute_form (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 0 (slot Push) [Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ substitute_form (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x 1 (slot Replace) [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition other_branch G P Q x r op xs (EH:head (body r)=invoke op xs)
  (HR:opcode_number op<>opcode_number (slot Replace)) (HA:opcode_number op<>opcode_number (slot Apply))
  (HS:opcode_number op<>opcode_number (slot SubstituteForm)) :
  branch r G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof. unfold branch,raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  rewrite EH;apply other_intro;assumption. Defined.
Definition all_branches G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (worker_bound P))))
  (HO:derives G (member (worker_table P) x)) :
  branches ArithmeticHereditaryProgram.program G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) Q (Succ (worker_bound P)) x (inst x (property P)).
Proof.
  unfold ArithmeticHereditaryProgram.program,all_operations,selected;cbn [map concat List.app].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  split;[exact (sort_branch G P Q x HM HR HB HO)|].
  split;[exact (variable_branch G P Q x HM HR HB HO)|].
  split;[exact (product_branch G P Q x HM HR HB HO)|].
  split;[exact (lambda_branch G P Q x HM HR HB HO)|].
  split;[exact (application_branch G P Q x HM HR HB HO)|].
  split;[exact (apply_sort_branch G P Q x HM HR HB HO)|].
  split;[exact (apply_variable_branch G P Q x HM HR HB HO)|].
  split;[exact (apply_product_branch G P Q x HM HR HB HO)|].
  split;[exact (apply_application_branch G P Q x HM HR HB HO)|].
  split;[exact (beta_branch G P Q x HM HR HB HO)|].
  split;[exact (substitution_branch G P Q x HM HR HB HO)|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate|discriminate]|].
  exact tt.
Defined.
End ArithmeticWorkerConstructionBranches.
Print Assumptions ArithmeticWorkerConstructionBranches.all_branches.
