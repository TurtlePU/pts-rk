(** Prefix tables can be reserved at a larger horizon than a local typing
    induction. Only these three numerical inclusions are used by the lift;
    reducing the horizon keeps the actual tables and their witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion ArithmeticOffsetSubstitutionSetup ArithmeticOffsetContextData
 ArithmeticSupportedLiftNumerics ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix
 ArithmeticPolynomialWorkerScope ArithmeticSerializationBounds ArithmeticSerializationCarrier ArithmeticTypingOffsetLimits ArithmeticBinaryConstructors.
Module ArithmeticSupportedPrefixCapacity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics.
Local Abbreviation sub:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation input P:=(ArithmeticOffsetSubstitutionSetup.source_bound (sub P)).
Local Abbreviation raw P:=(ArithmeticOffsetSubstitutionSetup.raw_source_bound (sub P)).
Definition capacity P h W D:=And (Le h (ArithmeticTypingOffsetParameters.amount P))
 (And (Le W (raw P)) (Le (floor D h) (input P))).
Lemma capacity_bounded P h W D:bounded (capacity P h W D).
Proof. repeat constructor. Qed.
Lemma capacity_ren P h W D f:rename_formula f (capacity P h W D)=capacity
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_term f h) (rename_term f W) (rename_term f D).
Proof. unfold capacity,floor,lookup_limit;cbn [rename_formula rename_term];
 rewrite !ArithmeticCallSyntax.invoke_rename,ArithmeticSerializationBounds.limit_rename,
 ArithmeticPolynomialWorkerScope.capacity_rename;cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition selected G C R N h W D a:derives G (capacity (ArithmeticSupportedLiftNumerics.selected C R N h W D a) h W D).
Proof. apply and_intro;[apply reflexive|apply and_intro;[apply raw_cover,reflexive|apply floor_input]]. Defined.
Definition floor_monotone G D E h k (HD:derives G (Le D E)) (HH:derives G (Le h k)):
 derives G (Le (floor D h) (floor E k)).
Proof.
 unfold floor;apply ArithmeticAdditionOrder.monotone;[exact HH|].
 apply ArithmeticAdditionOrder.monotone;[exact HD|].
 apply ArithmeticAdditionOrder.monotone.
 - unfold lookup_limit;repeat first [exact HD|apply reflexive|apply pair_monotone].
 - apply ArithmeticAdditionOrder.monotone;[apply reflexive|].
   apply ArithmeticSerializationBounds.limit_monotone,scope_monotone;exact HD.
Defined.
Definition restrict G P h W D k V E a I (H:derives G (capacity P h W D))
 (HK:derives G (Le k h)) (HV:derives G (Le V W)) (HE:derives G (Le E D)) (HA:derives G (Le k a)):
 derives G (capacity (ArithmeticTypingOffsetReamount.at_amount P a I) k V E).
Proof.
 apply and_intro;[exact HA|apply and_intro].
 - eapply transitive;[exact HV|eapply and_left;eapply and_right;exact H].
 - eapply transitive;[exact (floor_monotone _ E D k h HE HK)|do 2 eapply and_right;exact H].
Defined.
Section Covered.
Context (G:list formula) (P:ArithmeticTypingOffsetParameters.parameters) (h W D:term)
 (M:derives G (ArithmeticTypingOffsetSetup.conditions P)) (H:derives G (capacity P h W D)).
Definition raw_cover X (HX:derives G (Le X W)):derives G (Le X (raw P)).
Proof. eapply transitive;[exact HX|eapply and_left;eapply and_right;exact H]. Defined.
Definition depth_cover d (HD:derives G (Le d h)):derives G (Le d (input P)).
Proof. eapply transitive;[exact HD|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|do 2 eapply and_right;exact H]]. Defined.
Definition floor_output:derives G (Le (floor D h) (ArithmeticTypingOffsetParameters.out_bound P)).
Proof. eapply transitive;[do 2 eapply and_right;exact H|exact (input_output _ _ M)]. Defined.
Definition data_input:derives G (Le D (input P)).
Proof. eapply transitive;[|do 2 eapply and_right;exact H]. unfold floor;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition data_seed:derives G (Le D (ArithmeticOffsetContextData.seed (ArithmeticTypingOffsetParameters.contexts P))).
Proof. eapply transitive;[exact data_input|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition floor_context:derives G (Le (floor D h) (ArithmeticTypingOffsetParameters.context_bound P)).
Proof. eapply transitive;[do 2 eapply and_right;exact H|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (ArithmeticTypedOffsetPrefix.seed_context _ _ M)]. Defined.
Definition scope_context X (HX:derives G (Le X D)):
 derives G (Le (ArithmeticPolynomialWorkerScope.capacity X) (ArithmeticTypingOffsetParameters.context_bound P)).
Proof. eapply transitive;[apply scope_monotone;exact HX|].
 eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|].
 eapply transitive;[|exact floor_context]. unfold floor;ArithmeticTypingOffsetLimits.sum_cover. Defined.
Definition helper_original:derives G (Le W (ArithmeticTypingOffsetParameters.out_bound P)).
Proof. eapply transitive;[exact (raw_cover W (reflexive _ _))|exact (ArithmeticTypingOffsetInsertion.raw_target _ _ M)]. Defined.
Definition zero_capacity:derives G (Le (invoke Natural [Zero;Zero]) (ArithmeticTypingOffsetParameters.out_bound P)).
Proof. eapply transitive;[|exact floor_output]. unfold floor;ArithmeticTypingOffsetLimits.sum_cover. Defined.
Definition lookup_capacity E A n u (HE:derives G (Le E D)) (HA:derives G (Le A D))
 (HN:derives G (Le n D)) (HU:derives G (Le u D)):
 derives G (Le (invoke Lookup [binary GExtend E A;n;u]) (ArithmeticTypingOffsetParameters.out_bound P)).
Proof.
 eapply transitive with (t:=lookup_limit D).
 - repeat first [assumption|apply reflexive|apply pair_monotone].
 - eapply transitive;[|exact floor_output]. unfold floor;ArithmeticTypingOffsetLimits.sum_cover.
Defined.
Definition serialization_capacity X (HX:derives G (Le X D)):
 derives G (Le (ArithmeticSerializationBounds.limit (ArithmeticPolynomialWorkerScope.capacity X)) (ArithmeticTypingOffsetParameters.out_bound P)).
Proof. eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone,scope_monotone;exact HX|].
 eapply transitive;[|exact floor_output]. unfold floor;ArithmeticTypingOffsetLimits.sum_cover. Defined.
End Covered.
End ArithmeticSupportedPrefixCapacity.
Print Assumptions ArithmeticSupportedPrefixCapacity.selected.
Print Assumptions ArithmeticSupportedPrefixCapacity.restrict.
