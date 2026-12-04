(** A two-clause finite graph of paired environments with actual ReadN entry certificates bounded by b. This auxiliary relation retains the original ReadN predicate as its external premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHornProofs ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction ArithmeticNormalizedProgram.
Module ArithmeticEnvironmentReadbackProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornProofs.ArithmeticHornProofs ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition query n E F b:=invoke Context [n;E;F;b].
Definition empty_rule:=Rule {|head:=query (Var 0) (atom GEmpty) (atom GEmpty) (Var 1);premises:=[];guards:=[]|} 0.
Definition extension_rule:=Rule
 {|head:=query (Var 0) (binary GExtend (Var 1) (Var 4)) (binary GExtend (Var 2) (Var 5)) (Var 3);
   premises:=[query (Var 0) (Var 1) (Var 2) (Var 3);
   ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [Var 0;Var 4;Var 6;Var 5]];
   guards:=[LessEq (Var 6) (Var 3)]|} 1.
Definition program:=[empty_rule;extension_rule].
Definition model W T d L h:=least (operator program (shift_term W) (shift_term T) (shift_term d)) L h.
Definition fact L h n E F b:=ArithmeticCheckerFacts.fact L h Context [n;E;F;b].
Lemma query_rename n E F b f : rename_term f (query n E F b)=query (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f b).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst n E F b f : subst_term f (query n E F b)=query (subst_term f n) (subst_term f E) (subst_term f F) (subst_term f b).
Proof. reflexivity. Qed.
Lemma model_bounded W T d L h : bounded (model W T d L h).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma model_rename W T d L h f : rename_formula f (model W T d L h)=model (rename_term f W) (rename_term f T) (rename_term f d) (rename_term f L) (rename_term f h).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst W T d L h f : subst_formula f (model W T d L h)=model (subst_term f W) (subst_term f T) (subst_term f d) (subst_term f L) (subst_term f h).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma fact_bounded L h n E F b : bounded (fact L h n E F b).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_rename L h n E F b f : rename_formula f (fact L h n E F b)=fact (rename_term f L) (rename_term f h) (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f b).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst L h n E F b f : subst_formula f (fact L h n E F b)=fact (subst_term f L) (subst_term f h) (subst_term f n) (subst_term f E) (subst_term f F) (subst_term f b).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition exists_model G W T d h : derives G (BEx (capacity h) (model (shift_term W) (shift_term T) (shift_term d) (Var 0) (shift_term h))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term W) (shift_term T) (shift_term d)) h (operator_bounded _ _ _ _)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H. Defined.
Definition cases G W T d L h n E F b A
 (D:branches program G W T d L h (query n E F b) A)
 (HM:derives G (model W T d L h)) (HF:derives G (fact L h n E F b)) : derives G A.
Proof. eapply run;[exact D|eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]]. Defined.

End ArithmeticEnvironmentReadbackProgram.
