(** Sort payloads in a computed worker output must come from its source or an
    environment entry. This finite least relation tracks precisely the sort
    payload cap and accepts every variable index, so ordinary shifts preserve it. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticPairDeductions.
Module ArithmeticWorkerBodySortSupport.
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

Definition query b t:=invoke Context [b;t].
Definition leaf_rule variable:=Rule {|head:=query (Var 0) (unary (leaf_tag variable) (Var 1));premises:=[];
 guards:=if variable then [] else [LessEq (Var 1) (Var 0)]|} 0.
Definition node_rule q:=Rule {|head:=query (Var 0) (binary (tag q) (Var 1) (Var 2));
 premises:=[query (Var 0) (Var 1);query (Var 0) (Var 2)];guards:=[]|} 2.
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
Definition allowed (variable:bool) b a:=if variable then Eq Zero Zero else Le a b.
Definition leaf G V H variable b a (M:derives G (model V H)) (L:derives G (allowed variable b a))
 (B:derives G (Le (query b (unary (leaf_tag variable) a)) V)) : derives G (fact V H b (unary (leaf_tag variable) a)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (leaf_rule variable) (if variable then 1 else 0) V Zero Zero H (Succ V)
 (fun i=>match i with 0=>b|_=>a end) (query b (unary (leaf_tag variable) a)));
 [destruct variable;reflexivity|exact M| |destruct variable;apply eq_reflexivity| |destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity|apply successor_monotone;exact B].
 - intros [|[|i]] Hi;try (destruct variable;cbn in Hi;lia).
   + eapply transitive;[exact (call_field G Context [b;unary (leaf_tag variable) a] 0)|exact B].
   + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
     eapply transitive;[exact (call_field G Context [b;unary (leaf_tag variable) a] 1)|exact B].
 - destruct variable;[apply eq_reflexivity|apply and_intro;[exact L|apply eq_reflexivity]].
Defined.
Definition node G V H q b t u (M:derives G (model V H)) (T:derives G (fact V H b t)) (U:derives G (fact V H b u))
 (B:derives G (Le (query b (binary (tag q) t u)) V)) : derives G (fact V H b (binary (tag q) t u)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (node_rule q) (match q with PiNode=>2|LamNode=>3|AppNode=>4 end) V Zero Zero H (Succ V)
 (fun i=>match i with 0=>b|1=>t|_=>u end) (query b (binary (tag q) t u)));
 [destruct q;reflexivity|exact M| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |destruct q;apply eq_reflexivity|apply successor_monotone;exact B].
 - intros [|[|[|i]]] Hi;try (destruct q;cbn in Hi;lia);apply reflects;
   [exact (field_bound G H (Succ V) Context [b;t] 0 T)|exact (field_bound G H (Succ V) Context [b;t] 1 T)|exact (field_bound G H (Succ V) Context [b;u] 1 U)].
 - destruct q;change (derives G (And (inst (query b t) (predicate H (Succ V))) (And (inst (query b u) (predicate H (Succ V))) (Eq Zero Zero))));
   rewrite !predicate_inst;(apply and_intro;[exact T|apply and_intro;[exact U|apply eq_reflexivity]]).
Defined.
End ArithmeticWorkerBodySortSupport.
Print Assumptions ArithmeticWorkerBodySortSupport.exists_model.
