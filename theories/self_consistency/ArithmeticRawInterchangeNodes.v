(** Eliminate actual raw and original substitution node witnesses and combine the two recursive equalities. All annotated children and binder maps remain present. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant ArithmeticRawInterchangeNodeValues ArithmeticRawReplacementProgram ArithmeticRawReplacementNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionNodeView.
Module ArithmeticRawInterchangeNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations ArithmeticRawInterchangeInvariant.ArithmeticRawInterchangeInvariant.
Definition with_right G q P n k B d E F u w a b sa sb ub x y xa xb D ha hb Q
 (HM:derives G (conditions P))
 (HPA:derives G (at_code P a))
 (HPB:derives G (at_code P b))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);binary (tag q) a b]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HIA:derives G (input P Substitute [d;u;a;sa]))
 (HIB:derives G (input P Substitute [next q d;ub;b;sb]))
 (HIL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (input_table P) (Succ (input_bound P)) u ub))
 (EX:derives G (Eq x (binary (tag q) xa xb)))
 (HEA:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;sa;xa]))
 (HEB:derives G (raw P ArithmeticRawReplacementProgram.Replace [next q (Add n d);ArithmeticRawReplacementNodeView.environment q E D;sb;xb]))
 (HEL:derives G (ArithmeticRawReplacementNodeView.link q (raw_table P) (Succ (bound P)) E D))
 (HFA:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;a;ha]))
 (HFB:derives G (raw P ArithmeticRawReplacementProgram.Replace [next q (Succ (Add n d));ArithmeticRawReplacementNodeView.environment q F Q;b;hb]))
 (HFL:derives G (ArithmeticRawReplacementNodeView.link q (raw_table P) (Succ (bound P)) F Q))
 (HO:derives G (target P Substitute [d;w;binary (tag q) ha hb;y])) : derives G (Eq y x).
Proof.
 pose proof (push 3 (completion_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHM.
 pose proof (push 3 (completion_bound P) G _ HPA) as PHPA;unfold raise in PHPA;rewrite at_rename in PHPA;cbn [map rename_term] in PHPA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHPA.
 pose proof (push 3 (completion_bound P) G _ HPB) as PHPB;unfold raise in PHPB;rewrite at_rename in PHPB;cbn [map rename_term] in PHPB;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHPB.
 pose proof (push 3 (completion_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite base_scoped_rename in PHE;cbn [map rename_term] in PHE;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHE.
 pose proof (push 3 (completion_bound P) G _ HU) as PHU;unfold raise in PHU;rewrite source_rename in PHU;cbn [map rename_term] in PHU;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHU.
 pose proof (push 3 (completion_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map rename_term] in PHS;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHS.
 pose proof (push 3 (completion_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite represented_rename in PHR;cbn [map rename_term] in PHR;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHR.
 pose proof (push 3 (completion_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite env_scoped_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHC.
 pose proof (push 3 (completion_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite represented_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHF.
 pose proof (push 3 (completion_bound P) G _ HD) as PHD;unfold raise in PHD;rewrite env_scoped_rename in PHD;cbn [map rename_term] in PHD;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHD.
 pose proof (push 3 (completion_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite aligned_rename in PHA;cbn [map rename_term] in PHA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHA.
 pose proof (push 3 (completion_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite selected_rename in PHV;cbn [map rename_term] in PHV;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHV.
 pose proof (push 3 (completion_bound P) G _ HW) as PHW;unfold raise in PHW;rewrite raw_rename in PHW;cbn [map rename_term] in PHW;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHW.
 pose proof (push 3 (completion_bound P) G _ HIA) as PHIA;unfold raise in PHIA;rewrite input_rename in PHIA;cbn [map rename_term] in PHIA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHIA.
 pose proof (push 3 (completion_bound P) G _ HIB) as PHIB;unfold raise in PHIB;rewrite input_rename in PHIB;cbn [map rename_term] in PHIB;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHIB.
 pose proof (push 3 (completion_bound P) G _ HIL) as PHIL;unfold raise in PHIL;rewrite ArithmeticSubstitutionBinaryConstructors.link_rename in PHIL;cbn [map rename_term] in PHIL;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHIL.
 pose proof (push 3 (completion_bound P) G _ EX) as PEX;unfold raise in PEX;cbn [rename_formula] in PEX;cbn [map rename_term] in PEX;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PEX.
 pose proof (push 3 (completion_bound P) G _ HEA) as PHEA;unfold raise in PHEA;rewrite raw_rename in PHEA;cbn [map rename_term] in PHEA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHEA.
 pose proof (push 3 (completion_bound P) G _ HEB) as PHEB;unfold raise in PHEB;rewrite raw_rename in PHEB;cbn [map rename_term] in PHEB;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHEB.
 pose proof (push 3 (completion_bound P) G _ HEL) as PHEL;unfold raise in PHEL;rewrite ArithmeticRawReplacementNodeView.link_rename in PHEL;cbn [map rename_term] in PHEL;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHEL.
 pose proof (push 3 (completion_bound P) G _ HFA) as PHFA;unfold raise in PHFA;rewrite raw_rename in PHFA;cbn [map rename_term] in PHFA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHFA.
 pose proof (push 3 (completion_bound P) G _ HFB) as PHFB;unfold raise in PHFB;rewrite raw_rename in PHFB;cbn [map rename_term] in PHFB;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHFB.
 pose proof (push 3 (completion_bound P) G _ HFL) as PHFL;unfold raise in PHFL;rewrite ArithmeticRawReplacementNodeView.link_rename in PHFL;cbn [map rename_term] in PHFL;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHFL.
 pose proof (ArithmeticSubstitutionNodeView.node_view G q (completion_bound P) (completion_table P) d w ha hb y (completion_model G P HM) HO) as Hview.
 unfold ArithmeticSubstitutionNodeView.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;cbn [rename_formula].
 eapply transitivity;[eapply and_left;apply here|].
 eapply transitivity;[|apply symmetry;relax PEX].
 eapply ArithmeticRawInterchangeNodeValues.combine;
 [relax PHM|relax PHPA|relax PHPB|relax PHE|relax PHU|relax PHS|relax PHR|relax PHC|relax PHF|relax PHD|relax PHA|relax PHV|relax PHW|relax PHIA|relax PHIB|relax PHIL|relax PHEA|relax PHEB|relax PHEL|relax PHFA|relax PHFB|relax PHFL|eapply and_left;eapply and_right;eapply and_right;apply here|eapply and_right;eapply and_right;eapply and_right;apply here|eapply and_left;eapply and_right;apply here].
Defined.
Definition with_left G q P n k B d E F u w a b sa sb ub x h y xa xb D
 (HM:derives G (conditions P))
 (HPA:derives G (at_code P a))
 (HPB:derives G (at_code P b))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);binary (tag q) a b]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HIA:derives G (input P Substitute [d;u;a;sa]))
 (HIB:derives G (input P Substitute [next q d;ub;b;sb]))
 (HIL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (input_table P) (Succ (input_bound P)) u ub))
 (EX:derives G (Eq x (binary (tag q) xa xb)))
 (HEA:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;sa;xa]))
 (HEB:derives G (raw P ArithmeticRawReplacementProgram.Replace [next q (Add n d);ArithmeticRawReplacementNodeView.environment q E D;sb;xb]))
 (HEL:derives G (ArithmeticRawReplacementNodeView.link q (raw_table P) (Succ (bound P)) E D))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;binary (tag q) a b;h]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y x).
Proof.
 pose proof (push 3 (bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHM.
 pose proof (push 3 (bound P) G _ HPA) as PHPA;unfold raise in PHPA;rewrite at_rename in PHPA;cbn [map rename_term] in PHPA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHPA.
 pose proof (push 3 (bound P) G _ HPB) as PHPB;unfold raise in PHPB;rewrite at_rename in PHPB;cbn [map rename_term] in PHPB;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHPB.
 pose proof (push 3 (bound P) G _ HE) as PHE;unfold raise in PHE;rewrite base_scoped_rename in PHE;cbn [map rename_term] in PHE;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHE.
 pose proof (push 3 (bound P) G _ HU) as PHU;unfold raise in PHU;rewrite source_rename in PHU;cbn [map rename_term] in PHU;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHU.
 pose proof (push 3 (bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map rename_term] in PHS;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHS.
 pose proof (push 3 (bound P) G _ HR) as PHR;unfold raise in PHR;rewrite represented_rename in PHR;cbn [map rename_term] in PHR;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHR.
 pose proof (push 3 (bound P) G _ HC) as PHC;unfold raise in PHC;rewrite env_scoped_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHC.
 pose proof (push 3 (bound P) G _ HF) as PHF;unfold raise in PHF;rewrite represented_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHF.
 pose proof (push 3 (bound P) G _ HD) as PHD;unfold raise in PHD;rewrite env_scoped_rename in PHD;cbn [map rename_term] in PHD;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHD.
 pose proof (push 3 (bound P) G _ HA) as PHA;unfold raise in PHA;rewrite aligned_rename in PHA;cbn [map rename_term] in PHA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHA.
 pose proof (push 3 (bound P) G _ HV) as PHV;unfold raise in PHV;rewrite selected_rename in PHV;cbn [map rename_term] in PHV;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHV.
 pose proof (push 3 (bound P) G _ HW) as PHW;unfold raise in PHW;rewrite raw_rename in PHW;cbn [map rename_term] in PHW;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHW.
 pose proof (push 3 (bound P) G _ HIA) as PHIA;unfold raise in PHIA;rewrite input_rename in PHIA;cbn [map rename_term] in PHIA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHIA.
 pose proof (push 3 (bound P) G _ HIB) as PHIB;unfold raise in PHIB;rewrite input_rename in PHIB;cbn [map rename_term] in PHIB;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHIB.
 pose proof (push 3 (bound P) G _ HIL) as PHIL;unfold raise in PHIL;rewrite ArithmeticSubstitutionBinaryConstructors.link_rename in PHIL;cbn [map rename_term] in PHIL;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHIL.
 pose proof (push 3 (bound P) G _ EX) as PEX;unfold raise in PEX;cbn [rename_formula] in PEX;cbn [map rename_term] in PEX;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PEX.
 pose proof (push 3 (bound P) G _ HEA) as PHEA;unfold raise in PHEA;rewrite raw_rename in PHEA;cbn [map rename_term] in PHEA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHEA.
 pose proof (push 3 (bound P) G _ HEB) as PHEB;unfold raise in PHEB;rewrite raw_rename in PHEB;cbn [map rename_term] in PHEB;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHEB.
 pose proof (push 3 (bound P) G _ HEL) as PHEL;unfold raise in PHEL;rewrite ArithmeticRawReplacementNodeView.link_rename in PHEL;cbn [map rename_term] in PHEL;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHEL.
 pose proof (push 3 (bound P) G _ HO) as PHO;unfold raise in PHO;rewrite target_rename in PHO;cbn [map rename_term] in PHO;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHO.
 pose proof (ArithmeticRawReplacementNodeView.node_view G q (bound P) (syntax_table P) (Succ (bound P)) (raw_table P) (Succ (Add n d)) F a b h (raw_model G P HM) HJ) as Hview.
 unfold ArithmeticRawReplacementNodeView.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;cbn [rename_formula].
 eapply with_right;
 [relax PHM|relax PHPA|relax PHPB|relax PHE|relax PHU|relax PHS|relax PHR|relax PHC|relax PHF|relax PHD|relax PHA|relax PHV|relax PHW|relax PHIA|relax PHIB|relax PHIL|relax PEX|relax PHEA|relax PHEB|relax PHEL|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;eapply and_right;apply here|eapply and_left;eapply and_right;eapply and_right;apply here|].
 eapply transport;[|relax PHO];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_complete G q P n k B d E F u w a b sa sb ub x h y
 (HM:derives G (conditions P))
 (HPA:derives G (at_code P a))
 (HPB:derives G (at_code P b))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);binary (tag q) a b]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HIA:derives G (input P Substitute [d;u;a;sa]))
 (HIB:derives G (input P Substitute [next q d;ub;b;sb]))
 (HIL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (input_table P) (Succ (input_bound P)) u ub))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;binary (tag q) sa sb;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;binary (tag q) a b;h]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y x).
Proof.
 pose proof (push 3 (bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHM.
 pose proof (push 3 (bound P) G _ HPA) as PHPA;unfold raise in PHPA;rewrite at_rename in PHPA;cbn [map rename_term] in PHPA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHPA.
 pose proof (push 3 (bound P) G _ HPB) as PHPB;unfold raise in PHPB;rewrite at_rename in PHPB;cbn [map rename_term] in PHPB;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHPB.
 pose proof (push 3 (bound P) G _ HE) as PHE;unfold raise in PHE;rewrite base_scoped_rename in PHE;cbn [map rename_term] in PHE;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHE.
 pose proof (push 3 (bound P) G _ HU) as PHU;unfold raise in PHU;rewrite source_rename in PHU;cbn [map rename_term] in PHU;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHU.
 pose proof (push 3 (bound P) G _ HS) as PHS;unfold raise in PHS;rewrite input_rename in PHS;cbn [map rename_term] in PHS;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHS.
 pose proof (push 3 (bound P) G _ HR) as PHR;unfold raise in PHR;rewrite represented_rename in PHR;cbn [map rename_term] in PHR;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHR.
 pose proof (push 3 (bound P) G _ HC) as PHC;unfold raise in PHC;rewrite env_scoped_rename in PHC;cbn [map rename_term] in PHC;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHC.
 pose proof (push 3 (bound P) G _ HF) as PHF;unfold raise in PHF;rewrite represented_rename in PHF;cbn [map rename_term] in PHF;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHF.
 pose proof (push 3 (bound P) G _ HD) as PHD;unfold raise in PHD;rewrite env_scoped_rename in PHD;cbn [map rename_term] in PHD;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHD.
 pose proof (push 3 (bound P) G _ HA) as PHA;unfold raise in PHA;rewrite aligned_rename in PHA;cbn [map rename_term] in PHA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHA.
 pose proof (push 3 (bound P) G _ HV) as PHV;unfold raise in PHV;rewrite selected_rename in PHV;cbn [map rename_term] in PHV;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHV.
 pose proof (push 3 (bound P) G _ HW) as PHW;unfold raise in PHW;rewrite raw_rename in PHW;cbn [map rename_term] in PHW;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHW.
 pose proof (push 3 (bound P) G _ HIA) as PHIA;unfold raise in PHIA;rewrite input_rename in PHIA;cbn [map rename_term] in PHIA;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHIA.
 pose proof (push 3 (bound P) G _ HIB) as PHIB;unfold raise in PHIB;rewrite input_rename in PHIB;cbn [map rename_term] in PHIB;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHIB.
 pose proof (push 3 (bound P) G _ HIL) as PHIL;unfold raise in PHIL;rewrite ArithmeticSubstitutionBinaryConstructors.link_rename in PHIL;cbn [map rename_term] in PHIL;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHIL.
 pose proof (push 3 (bound P) G _ HJ) as PHJ;unfold raise in PHJ;rewrite raw_rename in PHJ;cbn [map rename_term] in PHJ;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHJ.
 pose proof (push 3 (bound P) G _ HO) as PHO;unfold raise in PHO;rewrite target_rename in PHO;cbn [map rename_term] in PHO;rewrite ?binary_rename,?ArithmeticRawReplacementNodeView.environment_rename,?next_rename,?bound_rename in PHO.
 pose proof (ArithmeticRawReplacementNodeView.node_view G q (bound P) (syntax_table P) (Succ (bound P)) (raw_table P) (Add n d) E sa sb x (raw_model G P HM) HL) as Hview.
 unfold ArithmeticRawReplacementNodeView.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;cbn [rename_formula].
 eapply with_left;
 [relax PHM|relax PHPA|relax PHPB|relax PHE|relax PHU|relax PHS|relax PHR|relax PHC|relax PHF|relax PHD|relax PHA|relax PHV|relax PHW|relax PHIA|relax PHIB|relax PHIL|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;eapply and_right;apply here|eapply and_left;eapply and_right;eapply and_right;apply here|relax PHJ|relax PHO].
Defined.

End ArithmeticRawInterchangeNodes.
