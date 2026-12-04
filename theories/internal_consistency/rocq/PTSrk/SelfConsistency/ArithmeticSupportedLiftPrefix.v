(** Derive both actual prefix extensions. Source declarations use the fixed
    original typing model; destination scope and normality come from the
    actual replacement. No extended-prefix hypothesis is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerLimits
 ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetLimits
 ArithmeticTypedOffsetPrefix ArithmeticOffsetContextData ArithmeticPolynomialWorkerScope ArithmeticSerializationBounds
 ArithmeticSerializationCarrier ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftInstances ArithmeticSupportedPrefixCapacity.
Module ArithmeticSupportedLiftPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics.
Definition extended_bound G N L C D E r l Z A T j
 (EC:derives G (Le E C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T)) :
 derives G (Le (binary GExtend E (nth j [r;l;Z;A;T] Zero)) D).
Proof.
 eapply transitive;[|exact UD];apply ArithmeticJointWorkerDataGuards.context;[exact EC|].
 eapply transitive;[exact (ArithmeticSupportedLiftInstances.original_field G N r l Z A T j HW)|].
 apply forget_successor,forget_successor,ArithmeticBoundedWorkerLimits.data_cover_0.
Defined.
Definition floor_context G C0 R0 N0 h V D q
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h V D q))) :
 derives G (Le (floor D h) (ArithmeticTypingOffsetParameters.context_bound (selected C0 R0 N0 h V D q))).
Proof.
 eapply transitive;[exact (floor_input G C0 R0 N0 h V D q)|].
 eapply transitive;[apply extend_left|exact (ArithmeticTypedOffsetPrefix.seed_context G _ MQ)].
Defined.
Definition scope_context G C0 R0 N0 h V D q X
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h V D q)))
 (XD:derives G (Le X D)) :
 derives G (Le (ArithmeticPolynomialWorkerScope.capacity X)
 (ArithmeticTypingOffsetParameters.context_bound (selected C0 R0 N0 h V D q))).
Proof.
 eapply transitive;[apply scope_monotone;exact XD|].
 eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|].
 eapply transitive;[|exact (floor_context G C0 R0 N0 h V D q MQ)].
 unfold floor;ArithmeticTypingOffsetLimits.sum_cover.
Defined.
Definition helper_original G C0 R0 N0 h V D q
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h V D q))) :
 derives G (Le V (ArithmeticTypingOffsetParameters.out_bound (selected C0 R0 N0 h V D q))).
Proof.
 eapply transitive;[exact (raw_cover G C0 R0 N0 h V D q V (reflexive G V))|].
 exact (ArithmeticTypingOffsetInsertion.raw_target G _ MQ).
Defined.
Definition source_covered G N L C (P:ArithmeticTypingOffsetParameters.parameters) h V D n Db d E r l Z A T a av
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h V D))
 (DH:derives G (Le (Succ d) h)) (EC:derives G (Le E C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (WB:derives G (fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (PE:derives G (ArithmeticTypedOffsetPrefix.state P n Db d E))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add n d;E;A;unary TSort a]))
 (NA:derives G (fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Add n d;A]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.src_original P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) Natural [a;av])) :
 derives G (ArithmeticTypedOffsetPrefix.state P n Db (Succ d) (binary GExtend E A)).
Proof.
 eapply ArithmeticTypedOffsetPrefix.extension;
 [exact MQ|exact (ArithmeticSupportedPrefixCapacity.depth_cover G P h V D CP (Succ d) DH)|
 exact (ArithmeticTypingOffsetCarrier.wf_scope G _ n Db MQ WB)|exact PE|
 exact (ArithmeticTypingOffsetModels.scope_original G _ MQ)|exact (ArithmeticTypingOffsetModels.scope_context_bound G _ MQ)|
 exact (ArithmeticTypingOffsetCarrier.typed_subject G _ (Add n d) E A (unary TSort a) MQ TA)|
 exact (ArithmeticTypingOffsetInsertion.auxiliary_fact G _ ArithmeticNormalizedProgram.Typing _ MQ TA)|
 exact (ArithmeticTypingOffsetInsertion.auxiliary_fact G _ ArithmeticNormalizedProgram.Normal _ MQ NA)|
 exact (ArithmeticTypingOffsetModels.old_fact G _ Natural _ MQ NV)|].
 eapply transitive;[exact (extended_bound G N L C D E r l Z A T 3 EC UD HW)|exact (ArithmeticSupportedPrefixCapacity.data_seed G P h V D CP)].
Defined.

Definition source G N L C C0 R0 N0 h V D q n Db d E r l Z A T a av
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h V D q)))
 (DH:derives G (Le (Succ d) h)) (EC:derives G (Le E C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (WB:derives G (fact N0 (Succ C0) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (PE:derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db d E))
 (TA:derives G (fact N0 (Succ C0) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add n d;E;A;unary TSort a]))
 (NA:derives G (fact N0 (Succ C0) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Add n d;A]))
 (NV:derives G (fact R0 (Succ C0) Natural [a;av])) :
 derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db (Succ d) (binary GExtend E A)).
Proof. exact (source_covered G N L C (selected C0 R0 N0 h V D q) h V D n Db d E r l Z A T a av MQ
 (ArithmeticSupportedPrefixCapacity.selected _ C0 R0 N0 h V D q) DH EC UD HW WB PE TA NA NV). Defined.
Definition destination G N L C C0 R0 N0 h V D q w n Db d F r Z A T a av
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (selected C0 R0 N0 h V D q)))
 (MW:derives G (ArithmeticBoundedWorkerSetup.conditions (ArithmeticSupportedLiftInstances.worker N L w)))
 (DH:derives G (Le (Succ d) h)) (FC:derives G (Le F C))
 (UD:derives G (Le (ArithmeticJointWorkerData.next_data N L C) D))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) V))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) V))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r (Add n d) Z A T))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N (Add n d) Z))
 (WB:derives G (fact N0 (Succ C0) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db d F))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.out_aux (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound (selected C0 R0 N0 h V D q)))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add n d;F;T;unary TSort a]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.out_original (selected C0 R0 N0 h V D q))
 (Succ (ArithmeticTypingOffsetParameters.out_bound (selected C0 R0 N0 h V D q))) Natural [a;av])) :
 derives G (ArithmeticTypedOffsetPrefix.state (selected C0 R0 N0 h V D q) n Db (Succ d) (binary GExtend F T)).
Proof.
 pose proof (ArithmeticBoundedWorkerSetup.source_conditions G (ArithmeticSupportedLiftInstances.worker N L w) MW) as MN.
 assert (XD:derives G (Le (ArithmeticHereditaryNormalSetup.worker_bound N) D)).
 { eapply transitive;[exact (ArithmeticSupportedLiftInstances.source_bound G N L C)|exact UD]. }
 eapply ArithmeticTypedOffsetPrefix.extension;
 [exact MQ|exact (depth_cover G C0 R0 N0 h V D q (Succ d) DH)|
 exact (ArithmeticTypingOffsetCarrier.wf_scope G _ n Db MQ WB)|exact PF|
 exact (ArithmeticBoundedWorkerSetup.scope_model G (ArithmeticSupportedLiftInstances.worker N L w) MW)|
 exact (scope_context G C0 R0 N0 h V D q (ArithmeticHereditaryNormalSetup.worker_bound N) MQ XD)|
 |exact TA| |exact NV|].
 - eapply ArithmeticPolynomialWorkerScope.replacement;
   [exact MN|exact (ArithmeticBoundedWorkerSetup.scope_model G (ArithmeticSupportedLiftInstances.worker N L w) MW)|
    apply reflexive|exact HW|exact NE].
 - eapply ArithmeticRelativeModelCarrier.two_model_fact;
   [| |exact (ArithmeticHereditaryNormalSetup.original_model G N MN)|
    exact (ArithmeticTypingOffsetModels.target_original G _ MQ)|exact (ArithmeticHereditaryNormalSetup.normal_model G N MN)|
    exact (ArithmeticTypingOffsetSetup.target_auxiliary G _ MQ)|
    exact (ArithmeticHereditaryNormal.replace_normal G N r (Add n d) Z A T MN HW NE)].
   + eapply transitive;[exact NB|].
     eapply transitive;[exact (helper_original G C0 R0 N0 h V D q MQ)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity G _ MQ)].
   + eapply transitive;[exact SB|exact (helper_original G C0 R0 N0 h V D q MQ)].
 - eapply transitive;[exact (extended_bound G N L C D F r (Add n d) Z A T 4 FC UD HW)|exact (data_seed G C0 R0 N0 h V D q)].
Defined.
End ArithmeticSupportedLiftPrefix.
Print Assumptions ArithmeticSupportedLiftPrefix.extended_bound.
Print Assumptions ArithmeticSupportedLiftPrefix.source.

Print Assumptions ArithmeticSupportedLiftPrefix.destination.

Print Assumptions ArithmeticSupportedLiftPrefix.source_covered.
