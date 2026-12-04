(** All four literal original substitution leaf clauses imply raw replacement interchange, retaining the original numeric witnesses and cutoff guards. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawInterchangeLeaves ArithmeticRawReplacementProgram ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments.
Module ArithmeticRawInterchangeLeafSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseArguments.ArithmeticClauseArguments.
Definition sort_step G P t n k B d E F u w s x h y
 (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);t]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HI:derives G (input P Substitute [d;u;t;s]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HO:derives G (target P Substitute [d;w;h;y])) :
 branch subst_sort G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (Eq y x).
Proof.
 pose proof (push 4 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 4 (input_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite aligned_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (push 4 (input_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite selected_rename in PHV;cbn [map rename_term] in PHV.
 pose proof (push 4 (input_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite raw_rename in PHL;cbn [map rename_term] in PHL.
 pose proof (push 4 (input_bound P) G _ HJ) as PHJ;unfold raise in PHJ;rewrite raw_rename in PHJ;cbn [map rename_term] in PHJ.
 pose proof (push 4 (input_bound P) G _ HW) as PHW;unfold raise in PHW;rewrite raw_rename in PHW;cbn [map rename_term] in PHW.
 pose proof (push 4 (input_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite target_rename in PHO;cbn [map rename_term] in PHO.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C subst_sort (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [d;u;t;s] 0 eq_refl (here _ _)) as ED;
 pose proof (argument C subst_sort (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [d;u;t;s] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C subst_sort (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [d;u;t;s] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C subst_sort (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [d;u;t;s] 3 eq_refl (here _ _)) as ES end.
 cbn [local_count nth] in ED,EU,ET,ES.
 eapply ArithmeticRawInterchangeLeaves.sort;[relax PHM| | |relax PHO].
 - eapply transport;[|relax PHL];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|relax PHJ];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition below_step G P t n k B d E F u w s x h y
 (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);t]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HI:derives G (input P Substitute [d;u;t;s]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HO:derives G (target P Substitute [d;w;h;y])) :
 branch subst_below G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (Eq y x).
Proof.
 assert (BD:derives G (Le d (bound P))) by (eapply transitive;[exact (input_field G P Substitute [d;u;t;s] 0 HI)|exact (input_raw_cover G P HM)]).
 pose proof (push 4 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 4 (input_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite aligned_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (push 4 (input_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite selected_rename in PHV;cbn [map rename_term] in PHV.
 pose proof (push 4 (input_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite raw_rename in PHL;cbn [map rename_term] in PHL.
 pose proof (push 4 (input_bound P) G _ HJ) as PHJ;unfold raise in PHJ;rewrite raw_rename in PHJ;cbn [map rename_term] in PHJ.
 pose proof (push 4 (input_bound P) G _ HW) as PHW;unfold raise in PHW;rewrite raw_rename in PHW;cbn [map rename_term] in PHW.
 pose proof (push 4 (input_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite target_rename in PHO;cbn [map rename_term] in PHO.
 pose proof (push 4 (input_bound P) G _ BD) as PBD;unfold raise in PBD;cbn [rename_formula] in PBD;rewrite bound_rename in PBD.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C subst_below (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] [d;u;t;s] 0 eq_refl (here _ _)) as ED;
 pose proof (argument C subst_below (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] [d;u;t;s] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C subst_below (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] [d;u;t;s] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C subst_below (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 2)] [d;u;t;s] 3 eq_refl (here _ _)) as ES end.
 cbn [local_count nth] in ED,EU,ET,ES.
 match goal with |-derives ?C _=>pose proof (premise C subst_below (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) 1 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as Hnum end.
 eapply ArithmeticRawInterchangeLeaves.below;[relax PHM|relax PBD|relax PHA|exact Hnum| | | |relax PHO].
 - eapply right_equality;[exact ED|]. exact (and_left _ _ _ (tests _ subst_below (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (here _ _))).
 - eapply transport;[|relax PHL];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|relax PHJ];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition selected_step G P t n k B d E F u w s x h y
 (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);t]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HI:derives G (input P Substitute [d;u;t;s]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HO:derives G (target P Substitute [d;w;h;y])) :
 branch subst_selected G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (Eq y x).
Proof.
 pose proof (push 3 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 3 (input_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite aligned_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (push 3 (input_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite selected_rename in PHV;cbn [map rename_term] in PHV.
 pose proof (push 3 (input_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite raw_rename in PHL;cbn [map rename_term] in PHL.
 pose proof (push 3 (input_bound P) G _ HJ) as PHJ;unfold raise in PHJ;rewrite raw_rename in PHJ;cbn [map rename_term] in PHJ.
 pose proof (push 3 (input_bound P) G _ HW) as PHW;unfold raise in PHW;rewrite raw_rename in PHW;cbn [map rename_term] in PHW.
 pose proof (push 3 (input_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite target_rename in PHO;cbn [map rename_term] in PHO.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C subst_selected (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1] [d;u;t;s] 0 eq_refl (here _ _)) as ED;
 pose proof (argument C subst_selected (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1] [d;u;t;s] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C subst_selected (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1] [d;u;t;s] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C subst_selected (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);Var 1] [d;u;t;s] 3 eq_refl (here _ _)) as ES end.
 cbn [local_count nth] in ED,EU,ET,ES.
 match goal with |-derives ?C _=>pose proof (premise C subst_selected (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) 1 Natural [Var 2;Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as Hnum end.
 eapply ArithmeticRawInterchangeLeaves.selected_case;[relax PHM| |relax PHV| | |relax PHW|relax PHO].
 - eapply transport;[|exact Hnum];split;[apply eq_reflexivity|split;[exact ED|exact tt]].
 - eapply transport;[|relax PHL];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply transitivity;[apply symmetry;exact ES|exact EU]|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|relax PHJ];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition above_step G P t n k B d E F u w s x h y
 (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);t]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HI:derives G (input P Substitute [d;u;t;s]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HO:derives G (target P Substitute [d;w;h;y])) :
 branch subst_above G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (Eq y x).
Proof.
 assert (BD:derives G (Le d (bound P))) by (eapply transitive;[exact (input_field G P Substitute [d;u;t;s] 0 HI)|exact (input_raw_cover G P HM)]).
 pose proof (push 5 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 5 (input_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite aligned_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (push 5 (input_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite selected_rename in PHV;cbn [map rename_term] in PHV.
 pose proof (push 5 (input_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite raw_rename in PHL;cbn [map rename_term] in PHL.
 pose proof (push 5 (input_bound P) G _ HJ) as PHJ;unfold raise in PHJ;rewrite raw_rename in PHJ;cbn [map rename_term] in PHJ.
 pose proof (push 5 (input_bound P) G _ HW) as PHW;unfold raise in PHW;rewrite raw_rename in PHW;cbn [map rename_term] in PHW.
 pose proof (push 5 (input_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite target_rename in PHO;cbn [map rename_term] in PHO.
 pose proof (push 5 (input_bound P) G _ BD) as PBD;unfold raise in PBD;cbn [rename_formula] in PBD;rewrite bound_rename in PBD.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C subst_above (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [d;u;t;s] 0 eq_refl (here _ _)) as ED;
 pose proof (argument C subst_above (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [d;u;t;s] 1 eq_refl (here _ _)) as EU;
 pose proof (argument C subst_above (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [d;u;t;s] 2 eq_refl (here _ _)) as ET;
 pose proof (argument C subst_above (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;unary TVar (Var 2);unary TVar (Var 3)] [d;u;t;s] 3 eq_refl (here _ _)) as ES end.
 cbn [local_count nth] in ED,EU,ET,ES.
 match goal with |-derives ?C _=>pose proof (premise C subst_above (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) 1 Natural [Var 2;Succ (Var 4)] ltac:(cbn;lia) eq_refl (here _ _)) as Hnum end.
 match goal with |-derives ?C _=>pose proof (premise C subst_above (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) 2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as Hpred end.
 eapply ArithmeticRawInterchangeLeaves.above;[relax PHM|relax PBD|relax PHA|exact Hnum|exact Hpred| | | |relax PHO].
 - eapply left_equality;[exact ED|]. exact (and_left _ _ _ (tests _ subst_above (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (here _ _))).
 - eapply transport;[|relax PHL];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|relax PHJ];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticRawInterchangeLeafSteps.
