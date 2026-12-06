(** Construct leaf normality, all annotated child steps and actual beta selection with explicit bounds. Beta obtains its substitute from internal raw totality and derives its output scope before building the literal WeakTarget and normal step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalChoiceBounds ArithmeticNormalChoiceModels ArithmeticNormalChoiceSyntax ArithmeticNormalConstructors ArithmeticNormalStepConstructors ArithmeticNormalStepProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackNodeCases ArithmeticReadbackImageSyntax ArithmeticScopeViews ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSyntax ArithmeticBetaPrefix.
Module ArithmeticNormalChoiceCore.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalChoiceBounds.ArithmeticNormalChoiceBounds ArithmeticNormalChoiceModels.ArithmeticNormalChoiceModels ArithmeticNormalChoiceSyntax.ArithmeticNormalChoiceSyntax ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.

Definition scope_n G B R n t (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (Le n B).
Proof. apply reflects;exact (field_bound G R (Succ B) Scope [n;t] 0 HS). Defined.
Definition scope_t G B R n t (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (Le t B).
Proof. apply reflects;exact (field_bound G R (Succ B) Scope [n;t] 1 HS). Defined.
Definition normal_bound G B R normal n t (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (Le (ArithmeticNormalizedProgram.query (normal_op normal) [n;t]) (limit B)).
Proof. apply ArithmeticNormalChoiceBounds.normal;[exact (scope_n G B R n t HS)|exact (scope_t G B R n t HS)]. Defined.
Definition leaf G variable B R A O H K D U N Q n a (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;unary (ArithmeticNormalConstructors.leaf_tag variable) a])) : derives G (result B N Q n (unary (ArithmeticNormalConstructors.leaf_tag variable) a)).
Proof.
 apply introduce_normal.
 eapply ArithmeticNormalConstructors.atomic;[exact (ArithmeticNormalChoiceModels.normal G B R A O H K D U N Q HM)| |exact (normal_bound G B R true n _ HS)].
 eapply ArithmeticNormalConstructors.leaf;[exact (ArithmeticNormalChoiceModels.normal G B R A O H K D U N Q HM)|exact (export_output G B R A O H K D U N Q Scope _ HM HS)|exact (normal_bound G B R false n _ HS)].
Defined.
Definition node_normal G q B R A O H K D U N Q n a b (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) a b])) (HA:derives G (ArithmeticNormalizedFacts.fact N (Succ (limit B)) (normal_op (first_normal q)) [n;a])) (HB:derives G (ArithmeticNormalizedFacts.fact N (Succ (limit B)) ArithmeticNormalizedProgram.Normal [next q n;b])) : derives G (result B N Q n (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticNormalConstructors.node G q (limit B) U (Succ (syntax B)) N n a b (ArithmeticNormalChoiceModels.normal G B R A O H K D U N Q HM) HA HB (normal_bound G B R (ArithmeticReadbackNodeCases.normal q) n _ HS)) as HN.
 apply introduce_normal;destruct q;first [exact HN|eapply ArithmeticNormalConstructors.atomic;[exact (ArithmeticNormalChoiceModels.normal G B R A O H K D U N Q HM)|exact HN|exact (normal_bound G B R true n _ HS)]].
Defined.
Definition left_value G q B R A O H K D U N Q n a b u (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) a b])) (HG:derives G (ArithmeticNormalStepProgram.left_guard q (limit B) Q a)) (HU:derives G (selected B Q n a u)) : derives G (result B N Q n (binary (tag q) a b)).
Proof.
 assert (HE:derives G (envelope (power B n (binary (tag q) a b)) (binary (tag q) u b))).
 { apply ArithmeticNormalChoiceBounds.binary_envelope;[eapply and_left;exact HU|apply ArithmeticNormalChoiceBounds.input_envelope]. }
 eapply introduce_step;apply and_intro;[exact HE|].
 eapply ArithmeticNormalStepConstructors.left;[exact (step G B R A O H K D U N Q HM)|eapply and_right;exact HU|exact HG|].
 apply ArithmeticNormalChoiceBounds.step;[exact (scope_n G B R n _ HS)|exact (scope_t G B R n _ HS)|exact HE].
Defined.
Definition left_positive G q B R A O H K D U N Q n a b (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) a b])) (HG:derives G (ArithmeticNormalStepProgram.left_guard q (limit B) Q a)) (HP:derives G (positive B Q n a)) : derives G (result B N Q n (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite models_rename in PHM;repeat progress (cbn [rename_term map] in PHM;rewrite ?binary_rename,?limit_rename in PHM).
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;repeat progress (cbn [rename_term map] in PHS;rewrite ?binary_rename,?limit_rename in PHS).
 pose proof (renaming _ _ Datatypes.S HG) as PHG;rewrite ArithmeticNormalStepProgram.left_guard_rename in PHG;repeat progress (cbn [rename_term map] in PHG;rewrite ?binary_rename,?limit_rename in PHG).
 unfold positive in HP;eapply ex_elim;[exact HP|];unfold shift_formula;rewrite result_rename,binary_rename.
 eapply (left_value _ q (shift_term B) (shift_term R) (shift_term A) (shift_term O) (shift_term H) (shift_term K) (shift_term D) (shift_term U) (shift_term N) (shift_term Q) (shift_term n) (shift_term a) (shift_term b) (Var 0));[apply under;exact PHM|apply under;exact PHS|apply under;exact PHG|].
 eapply and_right;apply here.
Defined.
Definition right_value G q B R A O H K D U N Q n a b u (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) a b])) (HG:derives G (ArithmeticNormalizedFacts.fact N (Succ (limit B)) (normal_op (first_normal q)) [n;a])) (HU:derives G (selected B Q (next q n) b u)) : derives G (result B N Q n (binary (tag q) a b)).
Proof.
 assert (HE:derives G (envelope (power B n (binary (tag q) a b)) (binary (tag q) a u))).
 { apply ArithmeticNormalChoiceBounds.binary_envelope;[apply ArithmeticNormalChoiceBounds.input_envelope|eapply and_left;exact HU]. }
 eapply introduce_step;apply and_intro;[exact HE|].
 eapply ArithmeticNormalStepConstructors.right;[exact (step G B R A O H K D U N Q HM)|eapply and_right;exact HU|exact HG|].
 apply ArithmeticNormalChoiceBounds.step;[exact (scope_n G B R n _ HS)|exact (scope_t G B R n _ HS)|exact HE].
Defined.
Definition right_positive G q B R A O H K D U N Q n a b (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;binary (tag q) a b])) (HG:derives G (ArithmeticNormalizedFacts.fact N (Succ (limit B)) (normal_op (first_normal q)) [n;a])) (HP:derives G (positive B Q (next q n) b)) : derives G (result B N Q n (binary (tag q) a b)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite models_rename in PHM;repeat progress (cbn [rename_term map] in PHM;rewrite ?binary_rename,?limit_rename in PHM).
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;repeat progress (cbn [rename_term map] in PHS;rewrite ?binary_rename,?limit_rename in PHS).
 pose proof (renaming _ _ Datatypes.S HG) as PHG;rewrite ArithmeticNormalizedFacts.fact_rename in PHG;repeat progress (cbn [rename_term map] in PHG;rewrite ?binary_rename,?limit_rename in PHG).
 unfold positive in HP;eapply ex_elim;[exact HP|];unfold shift_formula;rewrite result_rename,binary_rename.
 eapply (right_value _ q (shift_term B) (shift_term R) (shift_term A) (shift_term O) (shift_term H) (shift_term K) (shift_term D) (shift_term U) (shift_term N) (shift_term Q) (shift_term n) (shift_term a) (shift_term b) (Var 0));[apply under;exact PHM|apply under;exact PHS|apply under;exact PHG|].
 unfold shift_term;rewrite <-ArithmeticBinaryConstructors.next_rename.
 eapply and_right;apply here.
Defined.
Definition beta_value G B R A O H K D U N Q n a b v u (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;ArithmeticBetaPrefix.redex a b v])) (HE:derives G (envelope (ArithmeticRawSubstitutionBounds.exponent (offsets B) n b) u)) (HU:derives G (fact D (Succ (target B)) Substitute [Zero;v;b;u])) : derives G (result B N Q n (ArithmeticBetaPrefix.redex a b v)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G AppNode B R n (binary TLam a b) v (original G B R A O H K D U N Q HM) HS) as HP.
 pose proof (ArithmeticScopeViews.node_children G LamNode B R n a b (original G B R A O H K D U N Q HM) (and_left _ _ _ HP)) as HL.
 assert (HB:derives G (Le b (ArithmeticBetaPrefix.redex a b v))) by (eapply transitive;[apply forget_successor,second_bound|apply forget_successor,first_bound]).
 assert (HE2:derives G (envelope (power B n (ArithmeticBetaPrefix.redex a b v)) u)).
 { eapply enlarge;[apply ArithmeticNormalChoiceBounds.monotone;[apply reflexive|exact HB]|eapply enlarge;[apply old_power|exact HE]]. }
 pose proof (ArithmeticBetaPrefix.weak G (limit B) U (Succ (syntax B)) N n a b v u (ArithmeticNormalChoiceModels.normal G B R A O H K D U N Q HM) (ArithmeticNormalChoiceBounds.atomic_shape G B) (ArithmeticNormalChoiceBounds.normal_shape G B) (export_output G B R A O H K D U N Q Scope [n;a] HM (and_left _ _ _ HL)) (export_output G B R A O H K D U N Q Scope [Succ n;b] HM (and_right _ _ _ HL)) (export_output G B R A O H K D U N Q Scope [n;v] HM (and_right _ _ _ HP)) (target_output G B R A O H K D U N Q Substitute [Zero;v;b;u] HM HU) (substitute_scope G B R A O H K D U N Q n b v u HM (and_right _ _ _ HL) (and_right _ _ _ HP) HU) (ArithmeticNormalChoiceBounds.weak G B n _ u (scope_n G B R n _ HS) (scope_t G B R n _ HS) HE2)) as HW.
 eapply introduce_step;apply and_intro;[exact HE2|].
 eapply ArithmeticNormalStepConstructors.weak;[exact (step G B R A O H K D U N Q HM)|exact HW| |exact (ArithmeticNormalChoiceBounds.step G B n _ u (scope_n G B R n _ HS) (scope_t G B R n _ HS) HE2)].
 apply reflects;exact (field_bound G N (Succ (limit B)) Context [n;ArithmeticBetaPrefix.redex a b v;ArithmeticBetaPrefix.marker;u] 2 HW).
Defined.
Definition beta G B R A O H K D U N Q n a b v (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;ArithmeticBetaPrefix.redex a b v])) : derives G (result B N Q n (ArithmeticBetaPrefix.redex a b v)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G AppNode B R n (binary TLam a b) v (original G B R A O H K D U N Q HM) HS) as HP.
 pose proof (ArithmeticScopeViews.node_children G LamNode B R n a b (original G B R A O H K D U N Q HM) (and_left _ _ _ HP)) as HL.
 pose proof (substitute_total G B R A O H K D U N Q n b v HM (and_right _ _ _ HL) (and_right _ _ _ HP)) as SUB.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite models_rename in PHM;cbn [rename_term map] in PHM;rewrite ?ArithmeticBetaPrefix.redex_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [rename_term map] in PHS;rewrite ?ArithmeticBetaPrefix.redex_rename in PHS.
 unfold ArithmeticRawSubstitutionSyntax.certificate in SUB;eapply ex_elim;[exact SUB|];unfold shift_formula;rewrite result_rename,ArithmeticBetaPrefix.redex_rename.
 eapply (beta_value _ (shift_term B) (shift_term R) (shift_term A) (shift_term O) (shift_term H) (shift_term K) (shift_term D) (shift_term U) (shift_term N) (shift_term Q) (shift_term n) (shift_term a) (shift_term b) (shift_term v) (Var 0));[apply under;exact PHM|apply under;exact PHS|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.

End ArithmeticNormalChoiceCore.
