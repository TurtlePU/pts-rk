(** A public bounded result retaining all three actual progress models and the exact progress alternative. Its source premise contains only the original normalized, Head and Standard models, an actual Standard path and the existing normal target. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgressBounds ArithmeticStandardProgressSyntax ArithmeticStandardProgressSetup ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNeutralTraceSetup ArithmeticFiniteSetActions ArithmeticWitnessAssignments.
Module ArithmeticConstructedProgressSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardProgressBounds.ArithmeticStandardProgressBounds ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition inputs B R m N H S n t j u:=And (ArithmeticNormalizedFacts.model B R m N (Succ B)) (And (ArithmeticHeadPathProgram.model B N (Succ B) H) (And (ArithmeticStandardProgram.model B H (Succ B) S) (And (ArithmeticStandardProgram.fact B S n t j u) (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;u])))).
Definition normal_model G B R m N H S n t j u (HI:derives G (inputs B R m N H S n t j u)) : derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)).
Proof. eapply and_left;exact HI. Defined.
Definition head_model G B R m N H S n t j u (HI:derives G (inputs B R m N H S n t j u)) : derives G (ArithmeticHeadPathProgram.model B N (Succ B) H).
Proof. eapply and_left;eapply and_right;exact HI. Defined.
Definition standard_model G B R m N H S n t j u (HI:derives G (inputs B R m N H S n t j u)) : derives G (ArithmeticStandardProgram.model B H (Succ B) S).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HI. Defined.
Definition source G B R m N H S n t j u (HI:derives G (inputs B R m N H S n t j u)) : derives G (ArithmeticStandardProgram.fact B S n t j u).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Definition normal_target G B R m N H S n t j u (HI:derives G (inputs B R m N H S n t j u)) : derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;u]).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HI. Defined.
Lemma inputs_bounded B R m N H S n t j u : bounded (inputs B R m N H S n t j u).
Proof. unfold inputs;apply bounded_and;[apply ArithmeticNeutralTraceSetup.normalized_bounded|];apply bounded_and;[apply ArithmeticHeadPathProgram.model_bounded|];apply bounded_and;[apply ArithmeticStandardProgram.model_bounded|];apply bounded_and;[apply ArithmeticStandardProgram.fact_bounded|];apply ArithmeticNormalizedFacts.fact_bounded. Qed.
Lemma inputs_rename B R m N H S n t j u f : rename_formula f (inputs B R m N H S n t j u)=inputs (rename_term f B) (rename_term f R) (rename_term f m) (rename_term f N) (rename_term f H) (rename_term f S) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticNormalizedFacts.model_rename,ArithmeticHeadPathProgram.model_rename,ArithmeticStandardProgram.model_rename,ArithmeticStandardProgram.fact_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma inputs_subst B R m N H S n t j u f : subst_formula f (inputs B R m N H S n t j u)=inputs (subst_term f B) (subst_term f R) (subst_term f m) (subst_term f N) (subst_term f H) (subst_term f S) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold inputs;cbn [subst_formula];rewrite ArithmeticNeutralTraceSetup.normalized_subst,ArithmeticHeadPathProgram.model_subst,ArithmeticStandardProgram.model_subst,ArithmeticStandardProgram.fact_subst;unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.

Definition storage B:=capacity (Succ (limit B)).
Lemma storage_rename B f : rename_term f (storage B)=storage (rename_term f B).
Proof. unfold storage,capacity;cbn [rename_term];rewrite limit_rename;reflexivity. Qed.
Lemma storage_subst B f : subst_term f (storage B)=storage (subst_term f B).
Proof. unfold storage,capacity;cbn [subst_term];rewrite limit_subst;reflexivity. Qed.
Definition point B N n t j u K D Q:=And (ArithmeticHeadPathProgram.model (limit B) N (Succ B) K)
 (And (ArithmeticStandardProgram.model (limit B) K (Succ (limit B)) D)
 (And (ArithmeticNormalStepProgram.model (limit B) N (Succ B) Q)
 (ArithmeticStandardProgressSyntax.result B D Q n t j u))).
Definition package B N n t j u:=exists_block 3 (storage B)
 (point (up 3 B) (up 3 N) (up 3 n) (up 3 t) (up 3 j) (up 3 u) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded B N n t j u K D Q : bounded (point B N n t j u K D Q).
Proof. unfold point;apply bounded_and;[apply ArithmeticHeadPathProgram.model_bounded|apply bounded_and;[apply ArithmeticStandardProgram.model_bounded|apply bounded_and;[apply ArithmeticNormalStepProgram.model_bounded|apply ArithmeticStandardProgressSyntax.result_bounded]]]. Qed.
Lemma package_bounded B N n t j u : bounded (package B N n t j u).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename B N n t j u K D Q f : rename_formula f (point B N n t j u K D Q)=point (rename_term f B) (rename_term f N) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u) (rename_term f K) (rename_term f D) (rename_term f Q).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename,ArithmeticStandardProgram.model_rename,ArithmeticNormalStepProgram.model_rename,ArithmeticStandardProgressSyntax.result_rename,limit_rename;reflexivity. Qed.
Lemma point_subst B N n t j u K D Q f : subst_formula f (point B N n t j u K D Q)=point (subst_term f B) (subst_term f N) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u) (subst_term f K) (subst_term f D) (subst_term f Q).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.model_subst,ArithmeticStandardProgram.model_subst,ArithmeticNormalStepProgram.model_subst,ArithmeticStandardProgressSyntax.result_subst,limit_subst;reflexivity. Qed.

Lemma package_rename B N n t j u f : rename_formula f (package B N n t j u)=package (rename_term f B) (rename_term f N) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold package;rewrite block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst B N n t j u f : subst_formula f (package B N n t j u)=package (subst_term f B) (subst_term f N) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G B N n t j u K D Q
 (BK:derives G (Le K (storage B))) (BD:derives G (Le D (storage B))) (BQ:derives G (Le Q (storage B)))
 (HP:derives G (point B N n t j u K D Q)) : derives G (package B N n t j u).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun k=>match k with 0=>Q|1=>D|_=>K end)).
 - intros [|[|[|k]]] HK;try lia;assumption.
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.

End ArithmeticConstructedProgressSyntax.
