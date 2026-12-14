(** Export original numeric facts and construct the original sort Shift
    between accepted auxiliary offset outputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning.
Module ArithmeticOffsetShiftCoherenceOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition export G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (syntax_table P) (Succ (offset_bound P)) op xs)) :
 derives G (fact (completion_table P) (Succ (completion_bound P)) op xs).
Proof. eapply ArithmeticInterchangeCarrier.lift_fact;[exact (completion_capacity G P HM)|exact (original_model G P HM)|exact (completion_model G P HM)|exact HF]. Defined.
Definition head_bound G P k u v (HM:derives G (conditions P))
 (HK:derives G (Le k (offset_bound P))) (HU:derives G (Le u (offset_bound P))) (HV:derives G (Le v (offset_bound P))) :
 derives G (Le (invoke Shift [k;u;v]) (completion_bound P)).
Proof. eapply ArithmeticInterchangeCarrier.head_bound;[exact (completion_capacity G P HM)|exact HK|exact HU|exact HV]. Defined.
Definition sort_value G W R m T k d a u (HM:derives G (ArithmeticOffsetShiftProgram.model W R m T (Succ W)))
 (HF:derives G (fact T (Succ W) Shift [k;d;unary TSort a;u])) : derives G (Eq u (unary TSort a)).
Proof.
 eapply run;[|exact (ArithmeticOffsetShiftCases.leaf_invert G false W R m T (Succ W) k d a u HM HF)].
 split;[|exact tt].
 unfold branch,raise;cbn [rename_formula];rewrite unary_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticOffsetShiftProgram.sort_rule R m T (Succ W) Shift
 [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;d;unary TSort a;u] 2 eq_refl (here _ _)) as HI;
 pose proof (argument C ArithmeticOffsetShiftProgram.sort_rule R m T (Succ W) Shift
 [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;d;unary TSort a;u] 3 eq_refl (here _ _)) as HO end.
 cbn [nth] in HI,HO;unfold up in HI;rewrite unary_rename in HI.
 eapply ArithmeticEquality.transitivity;[apply symmetry;exact HO|exact HI].
Defined.
Definition sort G P k d a i u v (HM:derives G (conditions P))
 (HK:derives G (Le k (offset_bound P))) (HU:derives G (Le u (offset_bound P)))
 (HN:derives G (fact (syntax_table P) (Succ (offset_bound P)) Natural [a;i]))
 (EU:derives G (Eq u (unary TSort a)))
 (HF:derives G (renamed P k (Succ d) (unary TSort a) v)) : derives G (shifted P k u v).
Proof.
 pose proof (sort_value G _ _ _ _ k (Succ d) a v (offset_model G P HM) HF) as EV.
 eapply transport;[|eapply (ArithmeticShiftConstructors.copy _ false);[exact (completion_model G P HM)|exact (export G P Natural [a;i] HM HN)|apply eq_reflexivity|]].
 - split;[apply eq_reflexivity|split;[apply symmetry;exact EU|split;[apply symmetry;exact EV|exact tt]]].
 - eapply head_bound;[exact HM|exact HK|eapply left_equality;[exact EU|exact HU]|eapply left_equality;[exact EU|exact HU]].
Defined.
End ArithmeticOffsetShiftCoherenceOperations.
Print Assumptions ArithmeticOffsetShiftCoherenceOperations.sort.
