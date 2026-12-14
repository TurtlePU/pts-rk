(** The original annotated product, lambda and application substitution clauses use interchange only at strictly smaller source codes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant ArithmeticRawInterchangeNodes ArithmeticRawReplacementProgram ArithmeticSubstitutionBinaryConstructors ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments.
Module ArithmeticRawInterchangeNodeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant.ArithmeticRawInterchangeInvariant ArithmeticHornCases.ArithmeticHornCases ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseArguments.ArithmeticClauseArguments.
Definition node_step G q P t n k B d E F u w s x h y
 (HM:derives G (conditions P))
 (HP:derives G (before (property P) t))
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
 branch (ArithmeticSubstitutionBinaryConstructors.clause q) G (input_bound P) (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (Eq y x).
Proof.
 set (l:=ArithmeticSubstitutionBinaryConstructors.size q).
 pose proof (push l (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push l (input_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map rename_term] in PHP.
 pose proof (push l (input_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite base_scoped_rename in PHE;cbn [map rename_term] in PHE.
 pose proof (push l (input_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite source_rename in PHU;cbn [map rename_term] in PHU.
 pose proof (push l (input_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map rename_term] in PHS.
 pose proof (push l (input_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite represented_rename in PHR;cbn [map rename_term] in PHR.
 pose proof (push l (input_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite env_scoped_rename in PHC;cbn [map rename_term] in PHC.
 pose proof (push l (input_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite represented_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (push l (input_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite env_scoped_rename in PHD;cbn [map rename_term] in PHD.
 pose proof (push l (input_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite aligned_rename in PHA;cbn [map rename_term] in PHA.
 pose proof (push l (input_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite selected_rename in PHV;cbn [map rename_term] in PHV.
 pose proof (push l (input_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite input_rename in PHI;cbn [map rename_term] in PHI.
 pose proof (push l (input_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite raw_rename in PHL;cbn [map rename_term] in PHL.
 pose proof (push l (input_bound P) G _ HJ) as PHJ;unfold raise in PHJ;rewrite raw_rename in PHJ;cbn [map rename_term] in PHJ.
 pose proof (push l (input_bound P) G _ HW) as PHW;unfold raise in PHW;rewrite raw_rename in PHW;cbn [map rename_term] in PHW.
 pose proof (push l (input_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite target_rename in PHO;cbn [map rename_term] in PHO.
 unfold branch;rewrite ArithmeticSubstitutionBinaryConstructors.local_size;unfold raise;cbn [rename_formula];fold l.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticSubstitutionBinaryConstructors.clause q) (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [d;u;t;s] 0 (ArithmeticSubstitutionBinaryConstructors.head_exact q) (here _ _)) as ED;
 pose proof (argument C (ArithmeticSubstitutionBinaryConstructors.clause q) (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [d;u;t;s] 1 (ArithmeticSubstitutionBinaryConstructors.head_exact q) (here _ _)) as EU;
 pose proof (argument C (ArithmeticSubstitutionBinaryConstructors.clause q) (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [d;u;t;s] 2 (ArithmeticSubstitutionBinaryConstructors.head_exact q) (here _ _)) as ET;
 pose proof (argument C (ArithmeticSubstitutionBinaryConstructors.clause q) (input_table P) (Succ (input_bound P)) Substitute [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)] [d;u;t;s] 3 (ArithmeticSubstitutionBinaryConstructors.head_exact q) (here _ _)) as ES;
 pose proof (ArithmeticSubstitutionBinaryConstructors.first_premise C q (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (here _ _)) as Hfirst;
 pose proof (ArithmeticSubstitutionBinaryConstructors.second_premise C q (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (here _ _)) as Hbody;
 pose proof (ArithmeticSubstitutionBinaryConstructors.link_premise C q (input_table P) (Succ (input_bound P)) (invoke Substitute [d;u;t;s]) (here _ _)) as Hlink end.
 rewrite ArithmeticSubstitutionBinaryConstructors.local_size in ED,EU,ET,ES,Hfirst,Hbody,Hlink;fold l in ED,EU,ET,ES,Hfirst,Hbody,Hlink;cbn [nth] in ED,EU,ET,ES.
 eapply ArithmeticRawInterchangeNodes.node_complete;
 [relax PHM| | |relax PHE|relax PHU| |relax PHR|relax PHC|relax PHF|relax PHD|relax PHA|relax PHV|relax PHW| | | | | |relax PHO].
 - eapply prior_value;[relax PHP|eapply right_equality;[exact ET|apply first_bound]].
 - eapply prior_value;[relax PHP|eapply right_equality;[exact ET|apply second_bound]].
 - eapply transport;[|relax PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact ET|exact tt]].
 - eapply transport;[|exact Hfirst];split;[exact ED|split;[exact EU|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact Hbody];split;[eapply next_equal;exact ED|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticSubstitutionBinaryConstructors.link_equal;[exact EU|apply eq_reflexivity|exact Hlink].
 - eapply transport;[|relax PHL];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|relax PHJ];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact ET|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticRawInterchangeNodeSteps.
