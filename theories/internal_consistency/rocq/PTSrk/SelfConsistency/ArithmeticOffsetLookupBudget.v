(** A common lookup-head capacity depends on raw context and offset bounds,
    not on a preceding target model. No additional helper model is used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticOffsetSubstitutionSetup ArithmeticOffsetLookupOperations
 ArithmeticTermTowerBounds.
Module ArithmeticOffsetLookupBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetLookupOperations.ArithmeticOffsetLookupOperations.
Definition uniform B C O M:=invoke Lookup [binary GExtend M M;Add B C;O].
Lemma uniform_subst B C O M f : subst_term f (uniform B C O M)=
 uniform (subst_term f B) (subst_term f C) (subst_term f O) (subst_term f M).
Proof. reflexivity. Qed.
Definition dominates G P B M E A (HE:derives G (Le E M)) (HA:derives G (Le A M)) :
 derives G (Le (head_limit P B E A) (uniform B (source_bound P) (offset_bound P) M)).
Proof.
 unfold head_limit,uniform;apply pair_monotone;[apply reflexive|].
 apply pair_monotone;[|apply reflexive].
 unfold binary,unary;apply pair_monotone;[apply reflexive|apply pair_monotone;assumption].
Defined.
Definition height:=ArithmeticTermTowerBounds.height (uniform (Var 0) (Var 1) (Var 2) (Var 3)).
Definition bound G B C O M X (HB:derives G (Le B X)) (HC:derives G (Le C X))
 (HO:derives G (Le O X)) (HM:derives G (Le M X)) :
 derives G (Le (uniform B C O M) (ArithmeticTermTowerBounds.iterate height X)).
Proof.
 pose (s:=fun z=>match z with 0=>B|1=>C|2=>O|_=>M end).
 assert (HS:forall z,derives G (Le (s z) X)) by (intros [|[|[|z]]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (uniform (Var 0) (Var 1) (Var 2) (Var 3)) G s X HS) as H.
 rewrite uniform_subst in H;exact H.
Defined.
End ArithmeticOffsetLookupBudget.
Print Assumptions ArithmeticOffsetLookupBudget.dominates.
Print Assumptions ArithmeticOffsetLookupBudget.bound.
