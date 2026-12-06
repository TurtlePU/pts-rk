(** Counted paths of the EXISTING WeakTarget relation. This auxiliary graph
    introduces no syntax operation or PTS rule. Its finite least model exists in EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction.
Module ArithmeticHeadPathProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition query n t j u:=invoke Context [n;t;j;u].
Definition identity_rule:=Rule {|head:=query (Var 0) (Var 1) Zero (Var 1);premises:=[];guards:=[]|} 0.
Definition step_rule:=Rule {|head:=query (Var 0) (Var 1) (Succ (Var 2)) (Var 3);
 premises:=[query (Var 0) (Var 5) (Var 2) (Var 3);
 ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [Var 0;Var 1;Var 4;Var 5]];guards:=[]|} 1.
Definition program:=[identity_rule;step_rule].
Definition model V T m H:=least (operator program (shift_term V) (shift_term T) (shift_term m)) H (Succ V).
Definition fact V H n t j u:=ArithmeticCheckerFacts.fact H (Succ V) Context [n;t;j;u].
Lemma model_bounded V T m H : bounded (model V T m H).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma model_rename V T m H f : rename_formula f (model V T m H)=
 model (rename_term f V) (rename_term f T) (rename_term f m) (rename_term f H).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V T m H f : subst_formula f (model V T m H)=
 model (subst_term f V) (subst_term f T) (subst_term f m) (subst_term f H).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma fact_bounded V H n t j u : bounded (fact V H n t j u).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_rename V H n t j u f : rename_formula f (fact V H n t j u)=
 fact (rename_term f V) (rename_term f H) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst V H n t j u f : subst_formula f (fact V H n t j u)=
 fact (subst_term f V) (subst_term f H) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition exists_model G V T m : derives G (BEx (capacity (Succ V))
 (model (shift_term V) (shift_term T) (shift_term m) (Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V) (shift_term T) (shift_term m))
 (Succ V) (operator_bounded _ _ _ _)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
Definition cases G V T m H n t j u A
 (D:branches program G V T m H (Succ V) (query n t j u) A)
 (HM:derives G (model V T m H)) (HF:derives G (fact V H n t j u)) : derives G A.
Proof. eapply run;[exact D|eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]]. Defined.
Definition identity G V T m H n t (HM:derives G (model V T m H))
 (HB:derives G (Le (query n t Zero t) V)) : derives G (fact V H n t Zero t).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program identity_rule 0 V T m H (Succ V)
 (fun z=>match z with 0=>n|_=>t end) (query n t Zero t));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact HB].
 intros [|[|z]] Hz;try (cbn in Hz;exfalso;lia);eapply transitive;
 [exact (call_field G Context [n;t;Zero;t] 0)|exact HB|exact (call_field G Context [n;t;Zero;t] 1)|exact HB].
Defined.
Definition step G V T m H n t j u w s (HM:derives G (model V T m H))
 (HP:derives G (fact V H n s j u))
 (HW:derives G (ArithmeticCheckerFacts.fact T m (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (BW:derives G (Le w V)) (BS:derives G (Le s V))
 (HB:derives G (Le (query n t (Succ j) u) V)) : derives G (fact V H n t (Succ j) u).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program step_rule 1 V T m H (Succ V)
 (fun z=>match z with 0=>n|1=>t|2=>j|3=>u|4=>w|_=>s end) (query n t (Succ j) u));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone;exact HB].
 - intros [|[|[|[|[|[|z]]]]]] Hz;try (cbn in Hz;exfalso;lia).
   + eapply transitive;[exact (call_field G Context [n;t;Succ j;u] 0)|exact HB].
   + eapply transitive;[exact (call_field G Context [n;t;Succ j;u] 1)|exact HB].
   + apply forget_successor;eapply transitive;[exact (call_field G Context [n;t;Succ j;u] 2)|exact HB].
   + eapply transitive;[exact (call_field G Context [n;t;Succ j;u] 3)|exact HB].
   + exact BW.
   + exact BS.
 - change (derives G (And (inst (query n s j u) (predicate H (Succ V))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HP|apply eq_reflexivity].
 - change (derives G (And (inst (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;w;s]) (predicate T m)) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HW|apply eq_reflexivity].
Defined.
End ArithmeticHeadPathProgram.
Print Assumptions ArithmeticHeadPathProgram.exists_model.
Print Assumptions ArithmeticHeadPathProgram.identity.
Print Assumptions ArithmeticHeadPathProgram.step.
