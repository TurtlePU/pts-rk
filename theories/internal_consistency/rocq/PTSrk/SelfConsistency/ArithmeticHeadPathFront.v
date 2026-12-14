(** Exact zero-or-successor decomposition of the actual counted Head graph, with all three bounded witnesses and the literal external WeakTarget fact. Positive paths expose a one-count decrement internally. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadPathProgram ArithmeticHeadPathZero ArithmeticWitnessAssignments ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticNormalizedProgram.
Module ArithmeticHeadPathFront.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.

Definition point V H T m n t j u s d k:=And (Eq j (Succ k))
 (And (ArithmeticHeadPathProgram.fact V H n s k u)
 (ArithmeticCheckerFacts.fact T m (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;s])).
Definition positive V H T m n t j u:=exists_block 3 V
 (point (up 3 V) (up 3 H) (up 3 T) (up 3 m) (up 3 n) (up 3 t) (up 3 j) (up 3 u) (Var 2) (Var 1) (Var 0)).
Definition view V H T m n t j u:=Or (And (Eq j Zero) (Eq t u)) (positive V H T m n t j u).
Lemma point_bounded V H T m n t j u s d k : bounded (point V H T m n t j u s d k).
Proof. unfold point;apply bounded_and;[constructor|apply bounded_and;[apply ArithmeticHeadPathProgram.fact_bounded|apply ArithmeticCheckerFacts.fact_bounded]]. Qed.
Lemma point_rename V H T m n t j u s d k f : rename_formula f (point V H T m n t j u s d k)=
 point (rename_term f V) (rename_term f H) (rename_term f T) (rename_term f m) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u) (rename_term f s) (rename_term f d) (rename_term f k).
Proof. unfold point;cbn [rename_formula rename_term];rewrite ArithmeticHeadPathProgram.fact_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma point_subst V H T m n t j u s d k f : subst_formula f (point V H T m n t j u s d k)=
 point (subst_term f V) (subst_term f H) (subst_term f T) (subst_term f m) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u) (subst_term f s) (subst_term f d) (subst_term f k).
Proof. unfold point;cbn [subst_formula subst_term];rewrite ArithmeticHeadPathProgram.fact_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma positive_bounded V H T m n t j u : bounded (positive V H T m n t j u).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma positive_rename V H T m n t j u f : rename_formula f (positive V H T m n t j u)=
 positive (rename_term f V) (rename_term f H) (rename_term f T) (rename_term f m) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold positive;rewrite block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma positive_subst V H T m n t j u f : subst_formula f (positive V H T m n t j u)=
 positive (subst_term f V) (subst_term f H) (subst_term f T) (subst_term f m) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold positive;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma view_bounded V H T m n t j u : bounded (view V H T m n t j u).
Proof. unfold view;apply bounded_or;[apply bounded_and;constructor|apply positive_bounded]. Qed.
Lemma view_rename V H T m n t j u f : rename_formula f (view V H T m n t j u)=
 view (rename_term f V) (rename_term f H) (rename_term f T) (rename_term f m) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold view;cbn [rename_formula rename_term];rewrite positive_rename;reflexivity. Qed.
Lemma view_subst V H T m n t j u f : subst_formula f (view V H T m n t j u)=
 view (subst_term f V) (subst_term f H) (subst_term f T) (subst_term f m) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold view;cbn [subst_formula subst_term];rewrite positive_subst;reflexivity. Qed.
Definition introduce G V H T m n t j u s d k
 (BS:derives G (Le s V)) (BD:derives G (Le d V)) (BK:derives G (Le k V))
 (HP:derives G (point V H T m n t j u s d k)) : derives G (positive V H T m n t j u).
Proof. unfold positive;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 2=>s|1=>d|_=>k end)).
 - intros [|[|[|z]]] Hz;try lia;assumption.
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.
Definition identity_branch G V H T m n t j u :
 branch ArithmeticHeadPathProgram.identity_rule G V T m H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (view V H T m n t j u).
Proof.
 pose proof (ArithmeticHeadPathZero.identity_branch G V T m H n t j u) as HE.
 unfold branch,raise in *;rewrite view_rename;apply or_left;exact HE.
Defined.
Definition step_branch G V H T m n t j u :
 branch ArithmeticHeadPathProgram.step_rule G V T m H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (view V H T m n t j u).
Proof.
 unfold branch,raise;rewrite view_rename;apply or_right.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T m H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T m H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 1 eq_refl (here _ _)) as HT;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T m H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 2 eq_refl (here _ _)) as HJ;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T m H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 3 eq_refl (here _ _)) as HU;
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule T m H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule T m H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK
 end.
 eapply (introduce _ _ _ _ _ _ _ _ _ (Var 5) (Var 4) (Var 2)).
 - apply under,ArithmeticClauseAssignments.variable_bound;cbn;lia.
 - apply under,ArithmeticClauseAssignments.variable_bound;cbn;lia.
 - apply under,ArithmeticClauseAssignments.variable_bound;cbn;lia.
 - unfold point;apply and_intro;[apply symmetry;exact HJ|apply and_intro].
   + eapply ArithmeticFactTransport.transport;[|exact PATH].
     split;[exact HN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HU|exact tt]]]].
   + eapply ArithmeticFactTransport.transport;[|exact WEAK].
     split;[exact HN|split;[exact HT|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition front G V H T m n t j u (HM:derives G (ArithmeticHeadPathProgram.model V T m H))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u)) : derives G (view V H T m n t j u).
Proof. eapply ArithmeticHeadPathProgram.cases;[|exact HM|exact HF]. split;[apply identity_branch|split;[apply step_branch|exact tt]]. Defined.
Definition positive_front G V H T m n t j u (HM:derives G (ArithmeticHeadPathProgram.model V T m H))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u)) (HJ:derives G (Le (Succ Zero) j)) :
 derives G (positive V H T m n t j u).
Proof.
 eapply or_elim;[exact (front G V H T m n t j u HM HF)| |apply here].
 apply false_elim;eapply imp_elim;[apply successor_impossible|].
 eapply right_equality;[eapply and_left;apply here|apply under;exact HJ].
Defined.

End ArithmeticHeadPathFront.
