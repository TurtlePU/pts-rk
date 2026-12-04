(** Fixed numeric reservations for both origin-typing packages. The maximum
    binder amount, Shift-helper cover and actual data ceiling are independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram
 ArithmeticPolynomialWorkerScope ArithmeticScopePolynomialRecovery ArithmeticSerializationBounds
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetLimits ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier
 ArithmeticOffsetContextData ArithmeticTypedOffsetPrefix ArithmeticNormalizedProgram.
Module ArithmeticSupportedLiftNumerics.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition lookup_limit D:=invoke Lookup [binary GExtend D D;D;D].
Definition floor D h:=Add h (Add D (Add (lookup_limit D) (Add (invoke Natural [Zero;Zero])
 (ArithmeticSerializationBounds.limit (ArithmeticPolynomialWorkerScope.capacity D))))).
Definition selected C R N h W D (a:nat->term):=ArithmeticTypingOffsetLimits.instance C R N h W (floor D h)
 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) (a 15) (a 16) (a 17) (a 18) (a 19) (a 20) (a 21) (a 22) (a 23).
Definition floor_input G C R N h W D a : derives G (Le (floor D h)
 (ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions (selected C R N h W D a)))).
Proof. apply ArithmeticTypingOffsetLimits.input_cover_5. Defined.
Definition input_output G P (HP:derives G (ArithmeticTypingOffsetSetup.conditions P)) :
 derives G (Le (ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions P))
 (ArithmeticTypingOffsetParameters.out_bound P)).
Proof. eapply transitive;[exact (ArithmeticOffsetSubstitutionCarrier.source_to_target G _ (ArithmeticTypingOffsetModels.substitution_conditions G P HP))|
 exact (ArithmeticTypingOffsetSetup.substitution_capacity G P HP)]. Defined.
Definition floor_output G C R N h W D a
 (HP:derives G (ArithmeticTypingOffsetSetup.conditions (selected C R N h W D a))) :
 derives G (Le (floor D h) (ArithmeticTypingOffsetParameters.out_bound (selected C R N h W D a))).
Proof. eapply transitive;[apply floor_input|apply input_output;exact HP]. Defined.
Definition raw_cover G C R N h W D a X (HX:derives G (Le X W)) :
 derives G (Le X (ArithmeticOffsetSubstitutionSetup.raw_source_bound
 (ArithmeticTypingOffsetParameters.substitutions (selected C R N h W D a)))).
Proof. eapply transitive;[exact HX|apply ArithmeticTypingOffsetLimits.raw_cover_2]. Defined.
Definition depth_cover G C R N h W D a d (HD:derives G (Le d h)) :
 derives G (Le d (ArithmeticOffsetSubstitutionSetup.source_bound
 (ArithmeticTypingOffsetParameters.substitutions (selected C R N h W D a)))).
Proof. eapply transitive;[exact HD|apply ArithmeticTypingOffsetLimits.input_cover_4]. Defined.
Definition data_input G C R N h W D a : derives G (Le D
 (ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions (selected C R N h W D a)))).
Proof. eapply transitive;[|apply floor_input];unfold floor;ArithmeticTypingOffsetLimits.sum_cover. Defined.
Definition data_seed G C R N h W D a : derives G (Le D
 (ArithmeticOffsetContextData.seed (ArithmeticTypingOffsetParameters.contexts (selected C R N h W D a)))).
Proof. eapply transitive;[exact (data_input G C R N h W D a)|apply extend_left]. Defined.
Definition data_context G C R N h W D a
 (HP:derives G (ArithmeticTypingOffsetSetup.conditions (selected C R N h W D a))) :
 derives G (Le D (ArithmeticTypingOffsetParameters.context_bound (selected C R N h W D a))).
Proof. eapply transitive;[exact (data_seed G C R N h W D a)|apply ArithmeticTypedOffsetPrefix.seed_context;exact HP]. Defined.
Definition zero_capacity G C R N h W D a
 (HP:derives G (ArithmeticTypingOffsetSetup.conditions (selected C R N h W D a))) :
 derives G (Le (invoke Natural [Zero;Zero]) (ArithmeticTypingOffsetParameters.out_bound (selected C R N h W D a))).
Proof. eapply transitive;[|apply floor_output;exact HP];unfold floor;ArithmeticTypingOffsetLimits.sum_cover. Defined.
Definition lookup_capacity G C R N h W D a E A n u
 (HP:derives G (ArithmeticTypingOffsetSetup.conditions (selected C R N h W D a)))
 (HE:derives G (Le E D)) (HA:derives G (Le A D))
 (HN:derives G (Le n D)) (HU:derives G (Le u D)) :
 derives G (Le (invoke Lookup [binary GExtend E A;n;u])
 (ArithmeticTypingOffsetParameters.out_bound (selected C R N h W D a))).
Proof.
 eapply transitive with (t:=lookup_limit D).
 - apply pair_monotone;[apply reflexive|apply pair_monotone].
   + apply pair_monotone;[apply reflexive|apply pair_monotone;assumption].
   + apply pair_monotone;[exact HN|apply pair_monotone;[exact HU|apply reflexive]].
 - eapply transitive;[|apply floor_output;exact HP];unfold floor;ArithmeticTypingOffsetLimits.sum_cover.
Defined.
Definition scope_monotone G C D (HC:derives G (Le C D)) :
 derives G (Le (ArithmeticPolynomialWorkerScope.capacity C) (ArithmeticPolynomialWorkerScope.capacity D)).
Proof.
 assert (HS:derives G (Le (invoke Scope [C;C]) (invoke Scope [D;D]))).
 { apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HC|apply pair_monotone;[exact HC|apply reflexive]]]. }
 unfold ArithmeticPolynomialWorkerScope.capacity,ArithmeticScopePolynomialRecovery.capacity.
 apply ArithmeticAdditionOrder.monotone.
 - exact HS.
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HS|apply pair_monotone;[exact HS|apply reflexive]]].
Defined.
Definition serialization_capacity G C R N h W D a X
 (HP:derives G (ArithmeticTypingOffsetSetup.conditions (selected C R N h W D a)))
 (HX:derives G (Le X D)) :
 derives G (Le (ArithmeticSerializationBounds.limit (ArithmeticPolynomialWorkerScope.capacity X))
 (ArithmeticTypingOffsetParameters.out_bound (selected C R N h W D a))).
Proof. eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone,scope_monotone;exact HX|].
 eapply transitive;[|apply floor_output;exact HP];unfold floor;ArithmeticTypingOffsetLimits.sum_cover.
Defined.
Definition typing_capacity G C R N h W D a n E u V
 (HP:derives G (ArithmeticTypingOffsetSetup.conditions (selected C R N h W D a)))
 (HN:derives G (Le n D)) (HE:derives G (Le E D)) (HU:derives G (Le u D)) (HV:derives G (Le V D)) :
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;E;u;V])
 (ArithmeticTypingOffsetParameters.out_aux_bound (selected C R N h W D a))).
Proof.
 eapply transitive;[|exact (ArithmeticTypingOffsetSetup.typing_head_capacity G _ HP)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;
 [|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]]]];
 eapply transitive;[exact HN|apply data_context;exact HP|exact HE|apply data_context;exact HP|
 exact HU|apply data_context;exact HP|exact HV|apply data_context;exact HP].
Defined.
End ArithmeticSupportedLiftNumerics.
Print Assumptions ArithmeticSupportedLiftNumerics.raw_cover.
Print Assumptions ArithmeticSupportedLiftNumerics.lookup_capacity.
Print Assumptions ArithmeticSupportedLiftNumerics.serialization_capacity.
Print Assumptions ArithmeticSupportedLiftNumerics.typing_capacity.
