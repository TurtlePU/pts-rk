(** Derived inclusions and earlier lookup recovery for typed single substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram
 ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier
 ArithmeticTypedLiftSetup ArithmeticTypedLiftOperations ArithmeticTypedClassShift ArithmeticTypedEnvironmentSyntax
 ArithmeticContextLookupModelSyntax ArithmeticTypedSingleSetup ArithmeticTypedSingleVariable
 ArithmeticTypedSingleLookupNormal ArithmeticContextLookupRecovery.
Module ArithmeticTypedSingleOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup.
Definition context_lookup_cover G H : derives G
 (Le (ArithmeticTypingShiftSetup.context_bound (source_transport H)) (lookup_bound H)).
Proof. eapply transitive;[exact (call_field G Lookup
 [ArithmeticTypingShiftSetup.context_bound (source_transport H);ArithmeticTypingShiftSetup.context_bound (source_transport H);
 ArithmeticContextLookupModelSyntax.offset_limit (ArithmeticTypingShiftSetup.context_bound (source_transport H))] 0)|apply extend_left]. Defined.
Definition source_lookup_cover G H (HM:derives G (conditions H)) : derives G
 (Le (ArithmeticHereditaryNormalSetup.syntax_bound (source H)) (lookup_bound H)).
Proof. eapply transitive;[exact (ArithmeticTypedLiftSetup.source_syntax_cover G (lift_setup H) (models G H HM))|].
 eapply transitive;[exact (ArithmeticTypedSingleVariable.source_context_cover G (source_transport H)
 (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) (models G H HM)))|apply context_lookup_cover]. Defined.
Definition source_identity_cover G H (HM:derives G (conditions H)) : derives G
 (Le (ArithmeticHereditaryNormalSetup.syntax_bound (source H)) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))).
Proof. eapply transitive;[exact (source_lookup_cover G H HM)|exact (lookup_identity_cover G H HM)]. Defined.
Definition replacement_identity_cover G H (HM:derives G (conditions H)) : derives G
 (Le (ArithmeticTypingShiftSetup.repl_bound (source_transport H)) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))).
Proof. eapply transitive;[exact (ArithmeticTypingShiftCarrier.replacement_context_bound G (source_transport H)
 (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) (models G H HM)))|].
 eapply transitive;[apply context_lookup_cover|exact (lookup_identity_cover G H HM)]. Defined.
Definition identity_target_cover G H (HM:derives G (conditions H)) : derives G
 (Le (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)) (ArithmeticTypingShiftSetup.src_bound (target_transport H))).
Proof. eapply transitive;[exact (identity_syntax_cover G H HM)|exact (ArithmeticTypedLiftSetup.target_syntax_cover G (lift_setup H) (models G H HM))]. Defined.
Definition source_target_normal G H (HM:derives G (conditions H)) : derives G
 (Le (ArithmeticHereditaryNormalSetup.normal_bound (source H)) (ArithmeticTypingShiftSetup.src_bound (target_transport H))).
Proof. eapply transitive;[exact (source_normal_cover G H HM)|].
 eapply transitive;[exact (identity_normal_cover G H HM)|exact (ArithmeticTypedLiftSetup.target_normal_cover G (lift_setup H) (models G H HM))]. Defined.
Definition normal_identity G H n A (HM:derives G (conditions H))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal (source H) n A)) : derives G
 (ArithmeticIdentityReplaceSyntax.normal true (identity H) n A).
Proof. exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [n;A]
 (source_normal_cover G H HM) (source_identity_cover G H HM)
 (ArithmeticHereditaryNormalSetup.original_model G (source H) (ArithmeticTypedLiftSetup.source_model G (lift_setup H) (models G H HM)))
 (ArithmeticIdentityReplaceSetup.original_model G (identity H) (identity_model G H HM))
 (ArithmeticHereditaryNormalSetup.normal_model G (source H) (ArithmeticTypedLiftSetup.source_model G (lift_setup H) (models G H HM)))
 (ArithmeticIdentityReplaceSetup.normal_model G (identity H) (identity_model G H HM)) NA). Defined.
Definition target_typing G H n D t A (HM:derives G (conditions H))
 (HT:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D t A)) : derives G (ArithmeticTypedEnvironmentSyntax.typing (target H) n D t A).
Proof.
 pose proof (models G H HM) as M.
 eapply ArithmeticRelativeModelCarrier.two_model_fact.
 - eapply transitive;[exact (source_target_normal G H HM)|].
   eapply transitive;[exact (ArithmeticTypingShiftCarrier.source_auxiliary_bound G (target_transport H) (ArithmeticTypedLiftSetup.target_transport_model G (lift_setup H) M))|exact (ArithmeticTypedLiftSetup.target_output_normal_cover G (lift_setup H) M)].
 - eapply transitive;[exact (ArithmeticTypedLiftSetup.numeric_cover G (lift_setup H) M)|].
   eapply transitive;[exact (ArithmeticTypingShiftCarrier.source_target_bound G (target_transport H) (ArithmeticTypedLiftSetup.target_transport_model G (lift_setup H) M))|exact (ArithmeticTypedLiftSetup.target_output_cover G (lift_setup H) M)].
 - exact (ArithmeticHereditaryNormalSetup.original_model G (source H) (ArithmeticTypedLiftSetup.source_model G (lift_setup H) M)).
 - exact (ArithmeticHereditaryNormalSetup.original_model G (target H) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M)).
 - exact (ArithmeticHereditaryNormalSetup.normal_model G (source H) (ArithmeticTypedLiftSetup.source_model G (lift_setup H) M)).
 - exact (ArithmeticHereditaryNormalSetup.normal_model G (target H) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M)).
 - exact HT.
Defined.
Definition source_scope G H n D t A (HM:derives G (conditions H))
 (HT:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D t A)) : derives G
 (fact (ArithmeticIdentityReplaceSetup.syntax_table (identity H)) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) Scope [n;t]).
Proof.
 pose proof (models G H HM) as M.
 eapply ArithmeticModelCarrier.original_fact;
 [exact (replacement_identity_cover G H HM)|
 exact (ArithmeticTypingShiftSetup.replacement_original G (source_transport H) (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) M))|
 exact (ArithmeticIdentityReplaceSetup.original_model G (identity H) (identity_model G H HM))|].
 eapply ArithmeticTypingShiftCarrier.typed_subject;
 [exact (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) M)|].
 exact (ArithmeticTypedClassShift.source_typing G (source H) (source_transport H) n D t A
 (ArithmeticTypedLiftSetup.source_model G (lift_setup H) M) (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) M)
 (ArithmeticTypedLiftSetup.source_syntax_cover G (lift_setup H) M) (ArithmeticTypedLiftSetup.source_normal_cover G (lift_setup H) M) HT).
Defined.
Definition context G H n D t A (HM:derives G (conditions H))
 (HT:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D t A)) : derives G
 (fact (ArithmeticTypingShiftSetup.context_table (source_transport H)) (Succ (ArithmeticTypingShiftSetup.context_bound (source_transport H))) Context [n;D]).
Proof. exact (ArithmeticTypedSingleLookupNormal.context G (source H) (source_transport H) n D t A
 (ArithmeticTypedLiftSetup.source_model G (lift_setup H) (models G H HM)) (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) (models G H HM))
 (ArithmeticTypedLiftSetup.source_syntax_cover G (lift_setup H) (models G H HM)) (ArithmeticTypedLiftSetup.source_normal_cover G (lift_setup H) (models G H HM)) HT). Defined.
Definition recover G H n D t U i A (HM:derives G (conditions H))
 (HT:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D t U)) (HI:derives G (Le (Succ i) n))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) D i A)) : derives G
 (fact (lookup_table H) (Succ (lookup_bound H)) Lookup [D;i;A]).
Proof. eapply ArithmeticContextLookupRecovery.recover;
 [exact (ArithmeticTypingShiftSetup.context_original G (source_transport H) (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) (models G H HM)))|
 exact (lookup_model G H HM)|exact (ArithmeticHereditaryNormalSetup.original_model G (new_source H) (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) (models G H HM)))|
 apply reflexive|exact (ArithmeticTypedLiftSetup.coverage_cover G (lift_setup H) (models G H HM))|exact (context G H n D t U HM HT)|exact HI|exact HL].
Defined.
Definition lookup_normal G H n D t U i A (HM:derives G (conditions H))
 (HT:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D t U))
 (HL:derives G (fact (lookup_table H) (Succ (lookup_bound H)) Lookup [D;i;A])) : derives G
 (ArithmeticIdentityReplaceSyntax.normal true (identity H) n A).
Proof. exact (ArithmeticTypedSingleLookupNormal.construct G (source H) (identity H) (lookup_bound H)
 (lookup_table H) (lookup_aux H) n D t U i A
 (ArithmeticTypedLiftSetup.source_model G (lift_setup H) (models G H HM)) (identity_model G H HM)
 (lookup_model G H HM) (lookup_normal_model G H HM) (source_lookup_cover G H HM)
 (lookup_scope_cover G H HM) (lookup_normal_cover G H HM) HT HL). Defined.
End ArithmeticTypedSingleOperations.
Print Assumptions ArithmeticTypedSingleOperations.target_typing.
Print Assumptions ArithmeticTypedSingleOperations.lookup_normal.

