(** Literal sort and variable cases of original substitution interchange, including both selected variables. All numeral and Code guards are retained; the cancelling case receives an independently constructed original Substitute fact. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOperationLeaves ArithmeticSubstitutionVariableValues ArithmeticSubstitutionConstructors ArithmeticSubstitutionTransportLeaves ArithmeticSubstitutionFunctionality.
Module ArithmeticSubstitutionInterchangeLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionTransportLeaves.ArithmeticSubstitutionTransportLeaves.
Definition sort G W T j k u v sv w a i s x h (HM:derives G (model W T (Succ W))) (HJ:derives G (Le j k))
 (HN:derives G (fact T (Succ W) Natural [a;i])) (HC:derives G (fact T (Succ W) Code [w]))
 (Hfirst:derives G (fact T (Succ W) Substitute [j;u;unary TSort a;s]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;s;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;unary TSort a;h]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 pose proof (ArithmeticOperationLeaves.substitution_sort_value G W T (Succ W) j u a s HM Hfirst) as ES.
 pose proof (ArithmeticOperationLeaves.substitution_sort_value G W T (Succ W) (Succ k) sv a h HM HH) as EH.
 assert (EX:derives G (Eq x (unary TSort a))).
 { eapply ArithmeticOperationLeaves.substitution_sort_value;[exact HM|].
 eapply transport;[|exact Hsecond]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply values_transport;[exact EH|exact EX|].
 eapply (ArithmeticSubstitutionConstructors.copy _ false);[exact HM|exact HC|exact HN|apply eq_reflexivity|].
 exact (values_bound G W j w h x _ _ EH EX HB). Defined.
Definition below G W T j k u v sv w a i s x h (HM:derives G (model W T (Succ W))) (HJ:derives G (Le j k))
 (HN:derives G (fact T (Succ W) Natural [a;i])) (HI:derives G (Le (Succ i) j)) (HC:derives G (fact T (Succ W) Code [w]))
 (Hfirst:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;s;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;unary TVar a;h]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 pose proof (ArithmeticSubstitutionVariableValues.below_value G W T j u a i s HM HN HI Hfirst) as ES.
 pose proof (ArithmeticSubstitutionVariableValues.below_value G W T (Succ k) sv a i h HM HN (successor_right G (Succ i) k (transitive G (Succ i) j k HI HJ)) HH) as EH.
 assert (EX:derives G (Eq x (unary TVar a))).
 { eapply ArithmeticSubstitutionVariableValues.below_value;[exact HM|exact HN|eapply transitive;[exact HI|exact HJ]|].
 eapply transport;[|exact Hsecond]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply values_transport;[exact EH|exact EX|].
 eapply (ArithmeticSubstitutionConstructors.copy _ true);[exact HM|exact HC|exact HN|exact HI|].
 exact (values_bound G W j w h x _ _ EH EX HB). Defined.
Definition selected G W T j k u v sv w a s x h (HM:derives G (model W T (Succ W))) (HJ:derives G (Le j k))
 (HN:derives G (fact T (Succ W) Natural [a;j])) (HC:derives G (fact T (Succ W) Code [w]))
 (Hfirst:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;s;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;unary TVar a;h]))
 (HW:derives G (fact T (Succ W) Substitute [k;v;u;w]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 pose proof (ArithmeticSubstitutionVariableValues.selected_value G W T j u a s HM HN Hfirst) as ES.
 pose proof (ArithmeticSubstitutionVariableValues.below_value G W T (Succ k) sv a j h HM HN (successor_monotone G j k HJ) HH) as EH.
 assert (EX:derives G (Eq x w)).
 { eapply ArithmeticSubstitutionFunctionality.substitution_unique;[exact HM| |exact HW].
 eapply transport;[|exact Hsecond]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply values_transport;[exact EH|exact EX|].
 eapply ArithmeticSubstitutionConstructors.selected;[exact HM|exact HC|exact HN|].
 exact (values_bound G W j w h x _ _ EH EX HB). Defined.
Definition above_below G W T j k v sv w a i b x h (HM:derives G (model W T (Succ W)))
 (HN:derives G (fact T (Succ W) Natural [a;Succ i])) (HP:derives G (fact T (Succ W) Natural [b;i]))
 (HJ:derives G (Le j i)) (HK:derives G (Le (Succ i) k)) (HC:derives G (fact T (Succ W) Code [w]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;unary TVar b;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;unary TVar a;h]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 pose proof (ArithmeticSubstitutionVariableValues.below_value G W T k v b i x HM HP HK Hsecond) as EX.
 pose proof (ArithmeticSubstitutionVariableValues.below_value G W T (Succ k) sv a (Succ i) h HM HN (successor_monotone G (Succ i) k HK) HH) as EH.
 eapply values_transport;[exact EH|exact EX|].
 eapply ArithmeticSubstitutionConstructors.above;[exact HM|exact HC|exact HN|exact HP|exact HJ|].
 exact (values_bound G W j w h x _ _ EH EX HB). Defined.
Definition above_selected G W T j k v sv w a b x h (HM:derives G (model W T (Succ W)))
 (HN:derives G (fact T (Succ W) Natural [a;Succ k])) (HP:derives G (fact T (Succ W) Natural [b;k]))
 (Hsecond:derives G (fact T (Succ W) Substitute [k;v;unary TVar b;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;unary TVar a;h]))
 (Hcancel:derives G (fact T (Succ W) Substitute [j;w;sv;v])) : derives G (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 pose proof (ArithmeticSubstitutionVariableValues.selected_value G W T k v b x HM HP Hsecond) as EX.
 pose proof (ArithmeticSubstitutionVariableValues.selected_value G W T (Succ k) sv a h HM HN HH) as EH.
 exact (values_transport G W T j w h x sv v EH EX Hcancel). Defined.
Definition above_above G W T j k v sv w a i b c x h (HM:derives G (model W T (Succ W)))
 (HN:derives G (fact T (Succ W) Natural [a;Succ (Succ i)])) (HP:derives G (fact T (Succ W) Natural [b;Succ i]))
 (HQ:derives G (fact T (Succ W) Natural [c;i])) (HJ:derives G (Le j k)) (HK:derives G (Le k i))
 (HC:derives G (fact T (Succ W) Code [w])) (Hsecond:derives G (fact T (Succ W) Substitute [k;v;unary TVar b;x]))
 (HH:derives G (fact T (Succ W) Substitute [Succ k;sv;unary TVar a;h]))
 (HB:derives G (Le (invoke Substitute [j;w;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;w;h;x]).
Proof.
 pose proof (ArithmeticSubstitutionVariableValues.above_value G W T k v b i c x HM HP HQ HK Hsecond) as EX.
 pose proof (ArithmeticSubstitutionVariableValues.above_value G W T (Succ k) sv a (Succ i) b h HM HN HP (successor_monotone G k i HK) HH) as EH.
 eapply values_transport;[exact EH|exact EX|].
 eapply ArithmeticSubstitutionConstructors.above;[exact HM|exact HC|exact HP|exact HQ|eapply transitive;[exact HJ|exact HK]|].
 exact (values_bound G W j w h x _ _ EH EX HB). Defined.

End ArithmeticSubstitutionInterchangeLeaves.
