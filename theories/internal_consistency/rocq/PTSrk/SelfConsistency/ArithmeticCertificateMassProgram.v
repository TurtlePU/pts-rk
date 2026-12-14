(** A two-rule bounded mass graph for arbitrary numeric certificate fields.
    Opaque codes have mass c+1; paired codes combine child masses. This is
    intentionally nonfunctional and does not assert native certificate shape. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticPairDeductions ArithmeticTreeCodes.
Module ArithmeticCertificateMassProgram.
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
Definition opaque_rule:=Rule {|head:=query (Var 0) (Succ (Var 0));premises:=[];guards:=[]|} 0.
Definition pair_rule:=Rule {|head:=query (ArithmeticTreeCodes.pair_term (Var 0) (Var 1)) (Succ (Add (Var 2) (Var 3)));
 premises:=[query (Var 0) (Var 2);query (Var 1) (Var 3)];guards:=[]|} 2.
Definition program:=[opaque_rule;pair_rule].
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
Definition opaque G V H c (HM:derives G (model V H))
 (HB:derives G (Le (query c (Succ c)) V)) : derives G (fact V H c (Succ c)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program opaque_rule 0 V Zero Zero H (Succ V)
 (fun _=>c) (query c (Succ c)));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact HB].
 intros z Hz;eapply transitive;[exact (call_field G Context [c;Succ c] 0)|exact HB].
Defined.
Definition pair G V H x y a b (HM:derives G (model V H))
 (HA:derives G (fact V H x a)) (HB:derives G (fact V H y b))
 (HC:derives G (Le (query (ArithmeticTreeCodes.pair_term x y) (Succ (Add a b))) V)) :
 derives G (fact V H (ArithmeticTreeCodes.pair_term x y) (Succ (Add a b))).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program pair_rule 1 V Zero Zero H (Succ V)
 (fun z=>match z with 0=>x|1=>y|2=>a|_=>b end)
 (query (ArithmeticTreeCodes.pair_term x y) (Succ (Add a b))));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|apply successor_monotone;exact HC].
 - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia);apply reflects;
   [exact (field_bound G H (Succ V) Context [x;a] 0 HA)|exact (field_bound G H (Succ V) Context [y;b] 0 HB)|
    exact (field_bound G H (Succ V) Context [x;a] 1 HA)|exact (field_bound G H (Succ V) Context [y;b] 1 HB)].
 - change (derives G (And (inst (query x a) (predicate H (Succ V)))
   (And (inst (query y b) (predicate H (Succ V))) (Eq Zero Zero)))).
   rewrite !predicate_inst;apply and_intro;[exact HA|apply and_intro;[exact HB|apply eq_reflexivity]].
Defined.
End ArithmeticCertificateMassProgram.
