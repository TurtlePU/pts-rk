(** Least finite direct-offset contexts. The amount is fixed externally;
    lifting never presupposes the target well-formedness being proved. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticPositiveSyntax ArithmeticPositiveActions
 ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticContextInsertionBounds ArithmeticOffsetContextParameters ArithmeticOffsetContextData ArithmeticOffsetContextSyntax ArithmeticWitnessAssignments ArithmeticHornClosureLaws ArithmeticFiniteRelationConsequences.
Module ArithmeticOffsetContextRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
 ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters
 ArithmeticOffsetContextData.ArithmeticOffsetContextData.
Import ArithmeticOffsetContextSyntax.ArithmeticOffsetContextSyntax ArithmeticHornClosureLaws.ArithmeticHornClosureLaws.
Lemma operator_exact P I r q : inst q (formula_of (operator (rename_parameters S P)) (shift_term I) (shift_term r))=
 Or (base_at P q) (lift_at P I r q).
Proof. change (Or (inst q (formula_of (base_operator (rename_parameters S P)) (shift_term I) (shift_term r)))
 (inst q (formula_of (lift_operator (rename_parameters S P)) (shift_term I) (shift_term r)))=
 Or (base_at P q) (lift_at P I r q)). rewrite base_exact,lift_exact;reflexivity. Qed.
Definition introduce G P I r n D k E (HM:derives G (model P I r))
 (HB:derives G (Le (Succ (query n D k E)) r))
 (HC:derives G (Or (base_at P (query n D k E)) (lift_at P I r (query n D k E)))) :
 derives G (insertion I r n D k E).
Proof. apply and_intro;[exact HB|].
 eapply imp_elim;[eapply use_closed;[apply least_closed;exact HM|exact HB]|].
 rewrite <-instance_formula,operator_exact;exact HC.
Defined.
Definition base G P I r n D E (HM:derives G (model P I r))
 (HN:derives G (Le n (context_bound P))) (HD:derives G (Le D (context_bound P)))
 (HE:derives G (Le E (context_bound P))) (HW:derives G (wf P (Add n (amount P)) E))
 (HL:derives G (mapped P D E Zero)) (HC:derives G (code P E))
 (HX:derives G (enclosed P D E))
 (HB:derives G (Le (Succ (query n D Zero E)) r)) : derives G (insertion I r n D Zero E).
Proof.
 eapply introduce;[exact HM|exact HB|apply or_left].
 unfold base_at;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun j=>match j with 0=>n|1=>D|_=>E end)).
 - intros [|[|[|j]]] Hj;try (cbn in Hj;exfalso;lia);assumption.
 - rewrite base_point_subst,parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[apply eq_reflexivity|apply and_intro;[exact HW|apply and_intro;[exact HL|apply and_intro;assumption]]].
Defined.
Definition lift G P I r n D k E A B (HM:derives G (model P I r))
 (HN:derives G (Le n (context_bound P))) (HD:derives G (Le D (context_bound P)))
 (HK:derives G (Le k (context_bound P))) (HE:derives G (Le E (context_bound P)))
 (HA:derives G (Le A (context_bound P))) (HB:derives G (Le B (context_bound P)))
 (HP:derives G (insertion I r n D k E)) (HG:derives G (guards P n D k E A B))
 (HQ:derives G (Le (Succ (query (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B))) r)) :
 derives G (insertion I r (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B)).
Proof.
 eapply introduce;[exact HM|exact HQ|apply or_right].
 unfold lift_at;eapply (ArithmeticWitnessAssignments.witnesses _ 6 _ _ (fun j=>match j with 0=>n|1=>D|2=>k|3=>E|4=>A|_=>B end)).
 - intros [|[|[|[|[|[|j]]]]]] Hj;try (cbn in Hj;exfalso;lia);assumption.
 - rewrite lift_point_subst,parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[apply eq_reflexivity|apply and_intro;assumption].
Defined.
Definition invert G P I r n D k E (HM:derives G (model P I r)) (HF:derives G (insertion I r n D k E)) :
 derives G (Or (base_at P (query n D k E)) (lift_at P I r (query n D k E))).
Proof.
 rewrite <-operator_exact,instance_formula.
 eapply ArithmeticFiniteRelationConsequences.invert;
 [apply operator_bounded|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition cases G P I r n D k E Q (HM:derives G (model P I r)) (HF:derives G (insertion I r n D k E))
 (HB:derives (base_point (up_parameters 3 P) (up 3 (query n D k E)) (Var 0) (Var 1) (Var 2)::context 3 (context_bound P) G) (raise 3 Q))
 (HL:derives (lift_point (up_parameters 6 P) (up 6 I) (up 6 r) (up 6 (query n D k E))
 (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)::context 6 (context_bound P) G) (raise 6 Q)) : derives G Q.
Proof.
 eapply or_elim;[exact (invert G P I r n D k E HM HF)| |].
 - eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
   eapply weaken;[|exact HB];intros X [<-|HX];[left;reflexivity|right].
   eapply context_inclusion;[|exact HX];intros Y HY;right;exact HY.
 - eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here].
   eapply weaken;[|exact HL];intros X [<-|HX];[left;reflexivity|right].
   eapply context_inclusion;[|exact HX];intros Y HY;right;exact HY.
Defined.
End ArithmeticOffsetContextRules.
Print Assumptions ArithmeticOffsetContextRules.base.
Print Assumptions ArithmeticOffsetContextRules.lift.
Print Assumptions ArithmeticOffsetContextRules.cases.
