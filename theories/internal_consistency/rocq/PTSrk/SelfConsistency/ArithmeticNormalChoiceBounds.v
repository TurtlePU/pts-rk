(** Fixed elementary carriers and source-dependent output envelopes for scoped normal-order selection. Reuse raw substitution and binary-envelope arithmetic; include the literal beta filler certificates explicitly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionModelSyntax ArithmeticRawSubstitutionBounds ArithmeticScopeCarrier ArithmeticOffsetShiftEnvelopes ArithmeticBetaPrefix ArithmeticNormalStepProgram ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax ArithmeticExponentLaws.
Module ArithmeticNormalChoiceBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition offsets B:=ArithmeticRawSubstitutionModelSyntax.offsets B.
Definition target B:=ArithmeticRawSubstitutionModelSyntax.target B.
Definition syntax B:=Add (target B) (ArithmeticScopeCarrier.scope_limit (target B)).
Definition seed B:=Add (offsets B) ArithmeticBetaPrefix.marker.
Definition power B n t:=ArithmeticRawSubstitutionBounds.exponent (seed B) n t.
Definition call_limit B:=Exp (level 5 (power B B B)).
Definition limit B:=Add (call_limit B)
 (Add (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AShape [atom TSort])
      (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.NShape [ArithmeticBetaPrefix.filler])).
Lemma offsets_rename B f : rename_term f (offsets B)=offsets (rename_term f B).
Proof. unfold offsets;cbn [rename_term];rewrite ArithmeticRawSubstitutionModelSyntax.offsets_rename;reflexivity. Qed.
Lemma target_rename B f : rename_term f (target B)=target (rename_term f B).
Proof. unfold target;cbn [rename_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_rename;reflexivity. Qed.
Lemma syntax_rename B f : rename_term f (syntax B)=syntax (rename_term f B).
Proof. unfold syntax;cbn [rename_term];rewrite target_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma seed_rename B f : rename_term f (seed B)=seed (rename_term f B).
Proof. unfold seed;cbn [rename_term];rewrite offsets_rename,ArithmeticBetaPrefix.marker_rename;reflexivity. Qed.
Lemma power_rename B n t f : rename_term f (power B n t)=power (rename_term f B) (rename_term f n) (rename_term f t).
Proof. unfold power;cbn [rename_term];rewrite ArithmeticRawSubstitutionBounds.exponent_rename,seed_rename;reflexivity. Qed.
Lemma call_limit_rename B f : rename_term f (call_limit B)=call_limit (rename_term f B).
Proof. unfold call_limit;cbn [rename_term];rewrite level_rename,power_rename;reflexivity. Qed.
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit;cbn [rename_term];rewrite call_limit_rename;reflexivity. Qed.
Lemma offsets_subst B f : subst_term f (offsets B)=offsets (subst_term f B).
Proof. unfold offsets;cbn [subst_term];rewrite ArithmeticRawSubstitutionModelSyntax.offsets_subst;reflexivity. Qed.
Lemma target_subst B f : subst_term f (target B)=target (subst_term f B).
Proof. unfold target;cbn [subst_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_subst;reflexivity. Qed.
Lemma syntax_subst B f : subst_term f (syntax B)=syntax (subst_term f B).
Proof. unfold syntax;cbn [subst_term];rewrite target_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma seed_subst B f : subst_term f (seed B)=seed (subst_term f B).
Proof. unfold seed;cbn [subst_term];rewrite offsets_subst,ArithmeticBetaPrefix.marker_subst;reflexivity. Qed.
Lemma power_subst B n t f : subst_term f (power B n t)=power (subst_term f B) (subst_term f n) (subst_term f t).
Proof. unfold power;cbn [subst_term];rewrite ArithmeticRawSubstitutionBounds.exponent_subst,seed_subst;reflexivity. Qed.
Lemma call_limit_subst B f : subst_term f (call_limit B)=call_limit (subst_term f B).
Proof. unfold call_limit;cbn [subst_term];rewrite level_subst,power_subst;reflexivity. Qed.
Lemma limit_subst B f : subst_term f (limit B)=limit (subst_term f B).
Proof. unfold limit;cbn [subst_term];rewrite call_limit_subst;reflexivity. Qed.

Definition target_in_syntax G B : derives G (Le (target B) (syntax B)).
Proof. apply extend_right. Defined.
Definition scope_capacity G B : derives G (Le (ArithmeticScopeCarrier.scope_limit (target B)) (syntax B)).
Proof. apply extend_left. Defined.
Definition old_seed G B : derives G (Le (offsets B) (seed B)).
Proof. apply extend_right. Defined.
Definition source_seed G B : derives G (Le B (seed B)).
Proof. eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|apply old_seed]. Defined.
Definition marker_seed G B : derives G (Le ArithmeticBetaPrefix.marker (seed B)).
Proof. apply extend_left. Defined.
Definition monotone G B n t m s (HN:derives G (Le n m)) (HT:derives G (Le t s)) : derives G (Le (power B n t) (power B m s)).
Proof. apply ArithmeticRawSubstitutionBounds.monotone;assumption. Defined.
Definition old_power G B n t : derives G (Le (ArithmeticRawSubstitutionBounds.exponent (offsets B) n t) (power B n t)).
Proof. apply ArithmeticShiftEnvelopes.monotone;[apply ArithmeticAdditionOrder.left_monotone,old_seed|apply reflexive]. Defined.
Definition input_envelope G B n t : derives G (envelope (power B n t) t).
Proof. apply ArithmeticRawSubstitutionBounds.input_envelope. Defined.
Definition field_envelope G B t (HT:derives G (Le t B)) : derives G (envelope (power B B B) t).
Proof. apply ArithmeticRawSubstitutionBounds.replacement_envelope;eapply transitive;[exact HT|apply source_seed]. Defined.
Definition marker_envelope G B : derives G (envelope (power B B B) ArithmeticBetaPrefix.marker).
Proof. apply ArithmeticRawSubstitutionBounds.replacement_envelope,marker_seed. Defined.
Definition binary_envelope G B q n a b x y
 (HA:derives G (envelope (power B n a) x))
 (HB:derives G (envelope (power B (next q n) b) y)) :
 derives G (envelope (power B n (binary (tag q) a b)) (binary (tag q) x y)).
Proof. apply ArithmeticRawSubstitutionBounds.binary_envelope;assumption. Defined.
Definition level_order k l (H:k<=l) : forall G e,derives G (Le (level k e) (level l e)).
Proof. revert k H;induction l;intros [|k] H G e;[apply reflexive|exfalso;lia|apply level_increases|apply next_monotone,IHl;lia]. Defined.
Definition call G B op xs (HL:length xs<=4)
 (HE:field_envelopes G (power B B B) xs) : derives G (Le (invoke op xs) (limit B)).
Proof. eapply transitive;[eapply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|exact HE]|].
 eapply transitive with (t:=call_limit B);[apply ArithmeticExponentLaws.monotone,level_order;lia|apply extend_right]. Defined.
Definition normal G B normal n t (HN:derives G (Le n B)) (HT:derives G (Le t B)) : derives G (Le (ArithmeticNormalizedProgram.query (ArithmeticReadbackImageSyntax.normal_op normal) [n;t]) (limit B)).
Proof. apply call;[cbn;lia|split;[apply field_envelope;exact HN|split;[apply field_envelope;exact HT|exact tt]]]. Defined.
Definition step G B n t u (HN:derives G (Le n B)) (HT:derives G (Le t B))
 (HU:derives G (envelope (power B n t) u)) : derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u]) (limit B)).
Proof. apply call;[cbn;lia|split;[apply field_envelope;exact HN|split;[apply field_envelope;exact HT|split;[|exact tt]]]].
 eapply enlarge;[apply monotone;[exact HN|exact HT]|exact HU]. Defined.
Definition weak G B n t u (HN:derives G (Le n B)) (HT:derives G (Le t B))
 (HU:derives G (envelope (power B n t) u)) : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;ArithmeticBetaPrefix.marker;u]) (limit B)).
Proof. apply call;[cbn;lia|split;[apply field_envelope;exact HN|split;[apply field_envelope;exact HT|split;[apply marker_envelope|split;[|exact tt]]]]].
 eapply enlarge;[apply monotone;[exact HN|exact HT]|exact HU]. Defined.
Definition nonlambda G B t (HT:derives G (Le t B)) : derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.NonLambda [t]) (limit B)).
Proof. apply call;[cbn;lia|split;[apply field_envelope;exact HT|exact tt]]. Defined.
Definition atomic_shape G B : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AShape [atom TSort]) (limit B)).
Proof. unfold limit;eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition normal_shape G B : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.NShape [ArithmeticBetaPrefix.filler]) (limit B)).
Proof. unfold limit;eapply transitive;apply extend_left. Defined.

End ArithmeticNormalChoiceBounds.
