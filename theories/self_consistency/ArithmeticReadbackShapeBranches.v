(** All nine literal readback cases construct their certificate shape in
    the SAME finite model. The beta case reuses its actual NShape premises. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
Module ArithmeticReadbackShapeBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Definition atomic_branch G V R width T n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d))
 (HF:derives G (source V T Normal n t d v)) :
 branch read_atomic G V R width T (Succ V) (query (source_op Normal) [n;t;d;v]) (shape V T Normal d).
Proof.
 pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 V G _ HF) as PF;unfold raise in PF;rewrite source_rename in PF.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C read_atomic R width T (Succ V) (slot (source_op Normal))
 [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;d;v] 2 eq_refl (here _ _)) as ED;
 change (derives C (Eq (unary CVar (Var 2)) (up 4 d))) in ED end.
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C read_atomic R width T (Succ V)
 (query (source_op Normal) [n;t;d;v]) 0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?C _=>assert (S0:derives C (shape (up 4 V) (up 4 T) Atomic (Var 2))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply ArithmeticPairDeductions.right_bound]|exact F0]. }
 match goal with |-derives ?C _=>assert (HQ:derives C (Le (query (target_op Normal) [unary CVar (Var 2)]) (up 4 V))) end.
 { eapply left_equality;[apply symmetry,query_equal;exact ED|eapply query_bound;relax PF]. }
 eapply transport;[exact ED|].
 eapply (ArithmeticNormalizedConstruction.instance _ n_atomic 0 (up 4 V) (up 4 R) (up 4 width) (up 4 T) (fun _=>Var 2) (target_op Normal) [unary CVar (Var 2)]);
 [reflexivity|relax PM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HQ].
 - intros i Hi;change (i<1) in Hi;destruct i as [|i];try lia;apply under,variable_bound;lia.
 - match goal with |-derives ?C _=>change (derives C (And (inst (query (target_op Atomic) [Var 2]) (predicate (up 4 T) (Succ (up 4 V)))) (Eq Zero Zero))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply eq_reflexivity.
Defined.

Definition lambda_branch G V R width T n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d))
 (HF:derives G (source V T Normal n t d v)) :
 branch read_lambda G V R width T (Succ V) (query (source_op Normal) [n;t;d;v]) (shape V T Normal d).
Proof.
 pose proof (push 7 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 V G _ HF) as PF;unfold raise in PF;rewrite source_rename in PF.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C read_lambda R width T (Succ V) (slot (source_op Normal))
 [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [n;t;d;v] 2 eq_refl (here _ _)) as ED;
 change (derives C (Eq (binary CAbstraction (Var 3) (Var 4)) (up 7 d))) in ED end.
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C read_lambda R width T (Succ V)
 (query (source_op Normal) [n;t;d;v]) 0 (slot ReadN) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?C _=>assert (S0:derives C (shape (up 7 V) (up 7 T) Normal (Var 3))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply first_bound]|exact F0]. }
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C read_lambda R width T (Succ V)
 (query (source_op Normal) [n;t;d;v]) 1 (slot ReadN) [Succ (Var 0);Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as F1 end.
 match goal with |-derives ?C _=>assert (S1:derives C (shape (up 7 V) (up 7 T) Normal (Var 4))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply second_bound]|exact F1]. }
 match goal with |-derives ?C _=>assert (HQ:derives C (Le (query (target_op Normal) [binary CAbstraction (Var 3) (Var 4)]) (up 7 V))) end.
 { eapply left_equality;[apply symmetry,query_equal;exact ED|eapply query_bound;relax PF]. }
 eapply transport;[exact ED|].
 eapply (ArithmeticNormalizedConstruction.instance _ n_lambda 1 (up 7 V) (up 7 R) (up 7 width) (up 7 T) (fun i=>match i with 0=>Var 3|_=>Var 4 end) (target_op Normal) [binary CAbstraction (Var 3) (Var 4)]);
 [reflexivity|relax PM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HQ].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia;apply under,variable_bound;lia.
 - match goal with |-derives ?C _=>change (derives C (And (inst (query (target_op Normal) [Var 3]) (predicate (up 7 T) (Succ (up 7 V)))) (And (inst (query (target_op Normal) [Var 4]) (predicate (up 7 T) (Succ (up 7 V)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.

Definition expand_branch G V R width T n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d))
 (HF:derives G (source V T Normal n t d v)) :
 branch read_expand G V R width T (Succ V) (query (source_op Normal) [n;t;d;v]) (shape V T Normal d).
Proof.
 pose proof (push 6 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 6 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 6 V G _ HF) as PF;unfold raise in PF;rewrite source_rename in PF.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C read_expand R width T (Succ V) (slot (source_op Normal))
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;d;v] 2 eq_refl (here _ _)) as ED;
 change (derives C (Eq (binary CConversion (Var 2) (Var 3)) (up 6 d))) in ED end.
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C read_expand R width T (Succ V)
 (query (source_op Normal) [n;t;d;v]) 0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?C _=>assert (S0:derives C (shape (up 6 V) (up 6 T) Weak (Var 2))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply first_bound]|exact F0]. }
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C read_expand R width T (Succ V)
 (query (source_op Normal) [n;t;d;v]) 1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as F1 end.
 match goal with |-derives ?C _=>assert (S1:derives C (shape (up 6 V) (up 6 T) Normal (Var 3))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply second_bound]|exact F1]. }
 match goal with |-derives ?C _=>assert (HQ:derives C (Le (query (target_op Normal) [binary CConversion (Var 2) (Var 3)]) (up 6 V))) end.
 { eapply left_equality;[apply symmetry,query_equal;exact ED|eapply query_bound;relax PF]. }
 eapply transport;[exact ED|].
 eapply (ArithmeticNormalizedConstruction.instance _ n_expand 2 (up 6 V) (up 6 R) (up 6 width) (up 6 T) (fun i=>match i with 0=>Var 2|_=>Var 3 end) (target_op Normal) [binary CConversion (Var 2) (Var 3)]);
 [reflexivity|relax PM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HQ].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia;apply under,variable_bound;lia.
 - match goal with |-derives ?C _=>change (derives C (And (inst (query (target_op Weak) [Var 2]) (predicate (up 6 T) (Succ (up 6 V)))) (And (inst (query (target_op Normal) [Var 3]) (predicate (up 6 T) (Succ (up 6 V)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.

Definition sort_branch G V R width T n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d))
 (HF:derives G (source V T Atomic n t d v)) :
 branch read_sort G V R width T (Succ V) (query (source_op Atomic) [n;t;d;v]) (shape V T Atomic d).
Proof.
 pose proof (push 2 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 2 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 V G _ HF) as PF;unfold raise in PF;rewrite source_rename in PF.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C read_sort R width T (Succ V) (slot (source_op Atomic))
 [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] [n;t;d;v] 2 eq_refl (here _ _)) as ED;
 change (derives C (Eq (atom TSort) (up 2 d))) in ED end.
 match goal with |-derives ?C _=>assert (HQ:derives C (Le (query (target_op Atomic) [atom TSort]) (up 2 V))) end.
 { eapply left_equality;[apply symmetry,query_equal;exact ED|eapply query_bound;relax PF]. }
 eapply transport;[exact ED|].
 eapply (ArithmeticNormalizedConstruction.instance _ a_sort 3 (up 2 V) (up 2 R) (up 2 width) (up 2 T) (fun _=>Zero) (target_op Atomic) [atom TSort]);
 [reflexivity|relax PM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HQ].
 - intros i Hi;change (i<0) in Hi;exfalso;lia.
 - apply eq_reflexivity.
Defined.

Definition variable_branch G V R width T n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d))
 (HF:derives G (source V T Atomic n t d v)) :
 branch read_variable G V R width T (Succ V) (query (source_op Atomic) [n;t;d;v]) (shape V T Atomic d).
Proof.
 pose proof (push 2 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 2 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 V G _ HF) as PF;unfold raise in PF;rewrite source_rename in PF.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C read_variable R width T (Succ V) (slot (source_op Atomic))
 [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] [n;t;d;v] 2 eq_refl (here _ _)) as ED;
 change (derives C (Eq (atom TVar) (up 2 d))) in ED end.
 match goal with |-derives ?C _=>assert (HQ:derives C (Le (query (target_op Atomic) [atom TVar]) (up 2 V))) end.
 { eapply left_equality;[apply symmetry,query_equal;exact ED|eapply query_bound;relax PF]. }
 eapply transport;[exact ED|].
 eapply (ArithmeticNormalizedConstruction.instance _ a_variable 4 (up 2 V) (up 2 R) (up 2 width) (up 2 T) (fun _=>Zero) (target_op Atomic) [atom TVar]);
 [reflexivity|relax PM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HQ].
 - intros i Hi;change (i<0) in Hi;exfalso;lia.
 - apply eq_reflexivity.
Defined.

Definition product_branch G V R width T n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d))
 (HF:derives G (source V T Atomic n t d v)) :
 branch read_product G V R width T (Succ V) (query (source_op Atomic) [n;t;d;v]) (shape V T Atomic d).
Proof.
 pose proof (push 7 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 V G _ HF) as PF;unfold raise in PF;rewrite source_rename in PF.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C read_product R width T (Succ V) (slot (source_op Atomic))
 [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [n;t;d;v] 2 eq_refl (here _ _)) as ED;
 change (derives C (Eq (binary TPi (Var 3) (Var 4)) (up 7 d))) in ED end.
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C read_product R width T (Succ V)
 (query (source_op Atomic) [n;t;d;v]) 0 (slot ReadN) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?C _=>assert (S0:derives C (shape (up 7 V) (up 7 T) Normal (Var 3))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply first_bound]|exact F0]. }
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C read_product R width T (Succ V)
 (query (source_op Atomic) [n;t;d;v]) 1 (slot ReadN) [Succ (Var 0);Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as F1 end.
 match goal with |-derives ?C _=>assert (S1:derives C (shape (up 7 V) (up 7 T) Normal (Var 4))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply second_bound]|exact F1]. }
 match goal with |-derives ?C _=>assert (HQ:derives C (Le (query (target_op Atomic) [binary TPi (Var 3) (Var 4)]) (up 7 V))) end.
 { eapply left_equality;[apply symmetry,query_equal;exact ED|eapply query_bound;relax PF]. }
 eapply transport;[exact ED|].
 eapply (ArithmeticNormalizedConstruction.instance _ a_product 5 (up 7 V) (up 7 R) (up 7 width) (up 7 T) (fun i=>match i with 0=>Var 3|_=>Var 4 end) (target_op Atomic) [binary TPi (Var 3) (Var 4)]);
 [reflexivity|relax PM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HQ].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia;apply under,variable_bound;lia.
 - match goal with |-derives ?C _=>change (derives C (And (inst (query (target_op Normal) [Var 3]) (predicate (up 7 T) (Succ (up 7 V)))) (And (inst (query (target_op Normal) [Var 4]) (predicate (up 7 T) (Succ (up 7 V)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.

Definition application_branch G V R width T n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d))
 (HF:derives G (source V T Atomic n t d v)) :
 branch read_application G V R width T (Succ V) (query (source_op Atomic) [n;t;d;v]) (shape V T Atomic d).
Proof.
 pose proof (push 7 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 V G _ HF) as PF;unfold raise in PF;rewrite source_rename in PF.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C read_application R width T (Succ V) (slot (source_op Atomic))
 [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)] [n;t;d;v] 2 eq_refl (here _ _)) as ED;
 change (derives C (Eq (binary TApp (Var 3) (Var 4)) (up 7 d))) in ED end.
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C read_application R width T (Succ V)
 (query (source_op Atomic) [n;t;d;v]) 0 (slot ReadA) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?C _=>assert (S0:derives C (shape (up 7 V) (up 7 T) Atomic (Var 3))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply first_bound]|exact F0]. }
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C read_application R width T (Succ V)
 (query (source_op Atomic) [n;t;d;v]) 1 (slot ReadN) [Var 0;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as F1 end.
 match goal with |-derives ?C _=>assert (S1:derives C (shape (up 7 V) (up 7 T) Normal (Var 4))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply second_bound]|exact F1]. }
 match goal with |-derives ?C _=>assert (HQ:derives C (Le (query (target_op Atomic) [binary TApp (Var 3) (Var 4)]) (up 7 V))) end.
 { eapply left_equality;[apply symmetry,query_equal;exact ED|eapply query_bound;relax PF]. }
 eapply transport;[exact ED|].
 eapply (ArithmeticNormalizedConstruction.instance _ a_application 6 (up 7 V) (up 7 R) (up 7 width) (up 7 T) (fun i=>match i with 0=>Var 3|_=>Var 4 end) (target_op Atomic) [binary TApp (Var 3) (Var 4)]);
 [reflexivity|relax PM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HQ].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia;apply under,variable_bound;lia.
 - match goal with |-derives ?C _=>change (derives C (And (inst (query (target_op Atomic) [Var 3]) (predicate (up 7 T) (Succ (up 7 V)))) (And (inst (query (target_op Normal) [Var 4]) (predicate (up 7 T) (Succ (up 7 V)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.

Definition beta_branch G V R width T n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d))
 (HF:derives G (source V T Weak n t d v)) :
 branch target_beta G V R width T (Succ V) (query (source_op Weak) [n;t;d;v]) (shape V T Weak d).
Proof.
 pose proof (push 7 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 7 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 V G _ HF) as PF;unfold raise in PF;rewrite source_rename in PF.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C target_beta R width T (Succ V) (slot (source_op Weak))
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;v] 2 eq_refl (here _ _)) as ED;
 change (derives C (Eq (binary SContract (Var 4) (Var 5)) (up 7 d))) in ED end.
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C target_beta R width T (Succ V)
 (query (source_op Weak) [n;t;d;v]) 0 (slot NShape) [Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 pose proof F0 as S0.
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C target_beta R width T (Succ V)
 (query (source_op Weak) [n;t;d;v]) 1 (slot NShape) [Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F1 end.
 pose proof F1 as S1.
 match goal with |-derives ?C _=>assert (HQ:derives C (Le (query (target_op Weak) [binary SContract (Var 4) (Var 5)]) (up 7 V))) end.
 { eapply left_equality;[apply symmetry,query_equal;exact ED|eapply query_bound;relax PF]. }
 eapply transport;[exact ED|].
 eapply (ArithmeticNormalizedConstruction.instance _ w_beta 7 (up 7 V) (up 7 R) (up 7 width) (up 7 T) (fun i=>match i with 0=>Var 4|_=>Var 5 end) (target_op Weak) [binary SContract (Var 4) (Var 5)]);
 [reflexivity|relax PM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HQ].
 - intros i Hi;change (i<2) in Hi;destruct i as [|[|i]];try lia;apply under,variable_bound;lia.
 - match goal with |-derives ?C _=>change (derives C (And (inst (query (target_op Normal) [Var 4]) (predicate (up 7 T) (Succ (up 7 V)))) (And (inst (query (target_op Normal) [Var 5]) (predicate (up 7 T) (Succ (up 7 V)))) (Eq Zero Zero)))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply and_intro;[exact S1|].
   apply eq_reflexivity.
Defined.

Definition function_branch G V R width T n t d v
 (HM:derives G (ArithmeticNormalizedFacts.model V R width T (Succ V)))
 (HP:derives G (before (property V T) d))
 (HF:derives G (source V T Weak n t d v)) :
 branch target_function G V R width T (Succ V) (query (source_op Weak) [n;t;d;v]) (shape V T Weak d).
Proof.
 pose proof (push 5 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 5 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 V G _ HF) as PF;unfold raise in PF;rewrite source_rename in PF.
 unfold branch,raise;rewrite shape_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C target_function R width T (Succ V) (slot (source_op Weak))
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;v] 2 eq_refl (here _ _)) as ED;
 change (derives C (Eq (unary SAppLeft (Var 3)) (up 5 d))) in ED end.
 match goal with |-derives ?C _=>
 pose proof (recursive_premise C target_function R width T (Succ V)
 (query (source_op Weak) [n;t;d;v]) 0 (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?C _=>assert (S0:derives C (shape (up 5 V) (up 5 T) Weak (Var 3))) end.
 { eapply prior;[relax PP|eapply right_equality;[exact ED|apply ArithmeticPairDeductions.right_bound]|exact F0]. }
 match goal with |-derives ?C _=>assert (HQ:derives C (Le (query (target_op Weak) [unary SAppLeft (Var 3)]) (up 5 V))) end.
 { eapply left_equality;[apply symmetry,query_equal;exact ED|eapply query_bound;relax PF]. }
 eapply transport;[exact ED|].
 eapply (ArithmeticNormalizedConstruction.instance _ w_function 8 (up 5 V) (up 5 R) (up 5 width) (up 5 T) (fun _=>Var 3) (target_op Weak) [unary SAppLeft (Var 3)]);
 [reflexivity|relax PM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HQ].
 - intros i Hi;change (i<1) in Hi;destruct i as [|i];try lia;apply under,variable_bound;lia.
 - match goal with |-derives ?C _=>change (derives C (And (inst (query (target_op Weak) [Var 3]) (predicate (up 5 T) (Succ (up 5 V)))) (Eq Zero Zero))) end;rewrite !predicate_inst.
   apply and_intro;[exact S0|].
   apply eq_reflexivity.
Defined.

End ArithmeticReadbackShapeBranches.
