(** Structural node counts for the ORIGINAL annotated terms, as a bounded
    auxiliary least graph. Both fields are counted. No source rule is changed,
    and no natural-number truth is used as an EA deduction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticPairDeductions.
Module ArithmeticTermNodesProgram.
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
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors.

Definition query t s:=invoke Context [t;s].
Definition leaf_rule variable:=Rule {|head:=query (unary (leaf_tag variable) (Var 0)) (Succ Zero);premises:=[];guards:=[]|} 0.
Definition node_rule q:=Rule {|head:=query (binary (tag q) (Var 0) (Var 1)) (Succ (Add (Var 2) (Var 3)));
 premises:=[query (Var 0) (Var 2);query (Var 1) (Var 3)];guards:=[]|} 2.
Definition program:=[leaf_rule false;leaf_rule true;node_rule PiNode;node_rule LamNode;node_rule AppNode].
Definition model V H:=least (operator program (shift_term V) (shift_term Zero) (shift_term Zero)) H (Succ V).
Definition fact V H t s:=ArithmeticCheckerFacts.fact H (Succ V) Context [t;s].
Lemma model_bounded V H : bounded (model V H).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma model_rename V H f : rename_formula f (model V H)=model (rename_term f V) (rename_term f H).
Proof. unfold model;rewrite least_rename,(operator_rename program V Zero Zero f);reflexivity. Qed.
Lemma model_subst V H f : subst_formula f (model V H)=model (subst_term f V) (subst_term f H).
Proof. unfold model;rewrite least_subst,(relative_operator_subst program V Zero Zero f);reflexivity. Qed.
Lemma fact_bounded V H t s : bounded (fact V H t s).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_rename V H t s f : rename_formula f (fact V H t s)=fact (rename_term f V) (rename_term f H) (rename_term f t) (rename_term f s).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst V H t s f : subst_formula f (fact V H t s)=fact (subst_term f V) (subst_term f H) (subst_term f t) (subst_term f s).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition exists_model G V : derives G (BEx (capacity (Succ V)) (model (shift_term V) (Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V) (shift_term Zero) (shift_term Zero)) (Succ V) (operator_bounded _ _ _ _)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite (operator_rename program V Zero Zero Datatypes.S) in H;exact H.
Defined.
Definition cases G V H t s A
 (D:branches program G V Zero Zero H (Succ V) (query t s) A)
 (HM:derives G (model V H)) (HF:derives G (fact V H t s)) : derives G A.
Proof. eapply run;[exact D|eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]]. Defined.
Definition leaf G V H variable a (HM:derives G (model V H))
 (HB:derives G (Le (query (unary (leaf_tag variable) a) (Succ Zero)) V)) :
 derives G (fact V H (unary (leaf_tag variable) a) (Succ Zero)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (leaf_rule variable) (if variable then 1 else 0) V Zero Zero H (Succ V)
 (fun _=>a) (query (unary (leaf_tag variable) a) (Succ Zero)));
 [destruct variable;reflexivity|exact HM| |destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity|apply successor_monotone;exact HB].
 intros z Hz;eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
 eapply transitive;[exact (call_field G Context [unary (leaf_tag variable) a;Succ Zero] 0)|exact HB].
Defined.
Definition node G V H q a b i j (HM:derives G (model V H))
 (HA:derives G (fact V H a i)) (HB:derives G (fact V H b j))
 (HC:derives G (Le (query (binary (tag q) a b) (Succ (Add i j))) V)) :
 derives G (fact V H (binary (tag q) a b) (Succ (Add i j))).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (node_rule q) (match q with PiNode=>2|LamNode=>3|AppNode=>4 end) V Zero Zero H (Succ V)
 (fun z=>match z with 0=>a|1=>b|2=>i|_=>j end) (query (binary (tag q) a b) (Succ (Add i j))));
 [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |destruct q;apply eq_reflexivity|apply successor_monotone;exact HC].
 - intros [|[|[|[|z]]]] Hz;try (destruct q;cbn in Hz;exfalso;lia);apply reflects;
   [exact (field_bound G H (Succ V) Context [a;i] 0 HA)|exact (field_bound G H (Succ V) Context [b;j] 0 HB)|
    exact (field_bound G H (Succ V) Context [a;i] 1 HA)|exact (field_bound G H (Succ V) Context [b;j] 1 HB)].
 - destruct q;change (derives G (And (inst (query a i) (predicate H (Succ V)))
   (And (inst (query b j) (predicate H (Succ V))) (Eq Zero Zero))));
   rewrite !predicate_inst;(apply and_intro;[exact HA|apply and_intro;[exact HB|apply eq_reflexivity]]).
Defined.
End ArithmeticTermNodesProgram.
Print Assumptions ArithmeticTermNodesProgram.exists_model.
Print Assumptions ArithmeticTermNodesProgram.leaf.
Print Assumptions ArithmeticTermNodesProgram.node.
