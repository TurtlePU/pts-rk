(** Finite reflexive, transitive contextual beta reduction.
    The original pass clauses supply the two binder congruences and substitution in a computed lambda body. The extra application clause also permits an unreduced lambda-headed application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions
 ArithmeticFiniteComprehension ArithmeticFiniteLeastRelation ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction ArithmeticHornModelSubstitution
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticInductionSyntax ArithmeticHornProofs ArithmeticBoundedClauseSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassCarrier ArithmeticPositiveMonotonicity ArithmeticFiniteRelationInduction ArithmeticMembershipInterpretation ArithmeticStandardProgressSetup.
Module ArithmeticContextualBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticHornClosureLaws.ArithmeticHornClosureLaws
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticHornProofs.ArithmeticHornProofs.

Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Definition identity:=Rule {|head:=query (Var 0) (Var 1) (Var 1);premises:=[];guards:=[]|} 0.
Definition chain:=Rule {|head:=query (Var 0) (Var 1) (Var 3);premises:=[query (Var 0) (Var 1) (Var 2);query (Var 0) (Var 2) (Var 3)];guards:=[]|} 2.
Definition apply_rule:=Rule {|head:=query (Var 0) (binary TApp (Var 1) (Var 2)) (binary TApp (Var 3) (Var 4));
 premises:=[query (Var 0) (Var 1) (Var 3);query (Var 0) (Var 2) (Var 4)];guards:=[]|} 2.
Definition extra:=[identity;chain;apply_rule].
Definition relation V R m T d:=Either (ArithmeticWorkerBodyParallelProgram.relation V R m T d) (operator extra (shift_term V) (shift_term R) (shift_term m)).
Definition model V R m T d Z:=least (relation V R m T d) Z (Succ V).
Lemma relation_rename V R m T d f:rename (lift_rename f) (relation V R m T d)=relation (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f d).
Proof. unfold relation;cbn [rename];rewrite ArithmeticWorkerBodyParallelProgram.relation_rename,operator_rename;reflexivity. Qed.
Lemma model_rename V R m T d Z f:rename_formula f (model V R m T d Z)=model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f d) (rename_term f Z).
Proof. unfold model;rewrite least_rename,relation_rename;reflexivity. Qed.
Definition exists_model G V R m T d:derives G (BEx (capacity (Succ V)) (model (shift_term V) (shift_term R) (shift_term m) (shift_term T) (shift_term d) (Var 0))).
Proof. eapply eq_rect_r;[apply (construct_least G (relation V R m T d) (Succ V));unfold relation,ArithmeticWorkerBodyParallelProgram.relation;repeat constructor;apply operator_bounded|].
 unfold ArithmeticPositiveActions.insert;rewrite relation_rename;reflexivity. Defined.
Definition pass_closed G V R m T d Z (M:derives G (model V R m T d Z)):
 derives G (closed (ArithmeticWorkerBodyParallelProgram.relation V R m T d) Z (Succ V)).
Proof.
 pose proof (fresh_all G _ (least_closed _ _ _ _ M)) as C.
 apply all_intro,imp_intro,imp_intro,imp_intro.
 eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[relax C|do 2 apply under;apply here]|apply under,here]|apply or_left,here].
Defined.
Definition from_pass G V W R m T d Q Z n x y (B:derives G (Le V W))
 (M:derives G (ArithmeticWorkerBodyParallelProgram.model V R m T d Q)) (K:derives G (model W R m T d Z))
 (F:derives G (reach V Q n x y)):derives G (reach W Z n x y).
Proof.
 assert (P:derives G (ArithmeticFiniteRelationInduction.preservation (ArithmeticWorkerBodyParallelProgram.relation V R m T d) (ArithmeticMembershipInterpretation.membership Z) (Succ V))).
 {eapply ArithmeticParallelPassCarrier.preservation_law;[exact B|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|eapply pass_closed;exact K]. }
 pose proof (ArithmeticFiniteRelationInduction.induction G _ (ArithmeticMembershipInterpretation.membership Z) Q _ (ArithmeticMembershipInterpretation.membership_bounded Z) M P) as L.
 apply and_intro;[eapply transitive;[eapply and_left;exact F|apply successor_monotone;exact B]|
 eapply ArithmeticPositiveMonotonicity.use_included;[exact L|eapply and_left;exact F|eapply and_right;exact F]].
Defined.
Definition extra_rule G W R m T d Z n x y (M:derives G (model W R m T d Z)) (B:derives G (Le (query n x y) W))
 (F:derives G (program_at extra W R m Z (Succ W) (query n x y))):derives G (reach W Z n x y).
Proof. apply and_intro;[apply successor_monotone;exact B|].
 eapply imp_elim;[eapply use_closed;[exact (least_closed _ _ _ _ M)|apply successor_monotone;exact B]|].
 apply or_right;unfold program_at in F;rewrite instance_formula in F;exact F. Defined.
Definition refl G W R m T d Z n x (M:derives G (model W R m T d Z)) (B:derives G (Le (query n x x) W)):derives G (reach W Z n x x).
Proof.
 eapply extra_rule;[exact M|exact B|];eapply (ArithmeticRelativeHornConstruction.select_rule 0 extra identity);[reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ (fun i=>match i with 0=>n|_=>x end));[|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity].
 intros [|[|i]] H;[eapply transitive;[exact (call_field G Context [n;x;x] 0)|exact B]|eapply transitive;[exact (call_field G Context [n;x;x] 1)|exact B]|cbn in H;lia].
Defined.
Definition compose G W R m T d Z n x y z (M:derives G (model W R m T d Z)) (B:derives G (Le (query n x z) W))
 (F:derives G (reach W Z n x y)) (Y:derives G (reach W Z n y z)):derives G (reach W Z n x z).
Proof.
 eapply extra_rule;[exact M|exact B|];eapply (ArithmeticRelativeHornConstruction.select_rule 1 extra chain);[reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ (fun i=>match i with 0=>n|1=>x|2=>y|_=>z end));[|apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity].
 - intros [|[|[|[|i]]]] H;[exact (reflects _ _ _ (field_bound G Z (Succ W) Context [n;x;y] 0 F))|exact (reflects _ _ _ (field_bound G Z (Succ W) Context [n;x;y] 1 F))|
 exact (reflects _ _ _ (field_bound G Z (Succ W) Context [n;x;y] 2 F))|exact (reflects _ _ _ (field_bound G Z (Succ W) Context [n;y;z] 2 Y))|cbn in H;lia].
 - change (derives G (And (inst (query n x y) (predicate Z (Succ W))) (And (inst (query n y z) (predicate Z (Succ W))) (Eq Zero Zero)))).
   rewrite !predicate_inst;apply and_intro;[exact F|apply and_intro;[exact Y|apply eq_reflexivity]].
Defined.
End ArithmeticContextualBeta.
Print Assumptions ArithmeticContextualBeta.exists_model.
Print Assumptions ArithmeticContextualBeta.from_pass.
Print Assumptions ArithmeticContextualBeta.compose.
