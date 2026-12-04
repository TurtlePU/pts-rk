(** Optional contraction at a computed lambda head in one bottom-up pass on
    annotated syntax. The only external premise is the original substitution. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyParallelProgram ArithmeticContextualBeta.
Module ArithmeticSuperdevelopment.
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
Local Abbreviation binder_rule:=ArithmeticWorkerBodyParallelProgram.binder_rule.
Local Abbreviation binder_tag:=ArithmeticWorkerBodyParallelProgram.binder_tag.
Local Abbreviation beta_rule:=ArithmeticWorkerBodyParallelProgram.beta_rule.
Local Abbreviation identity:=ArithmeticContextualBeta.identity.
Local Abbreviation apply_rule:=ArithmeticContextualBeta.apply_rule.
Definition rules:=[identity;binder_rule TPi;binder_rule TLam;apply_rule;beta_rule].
Definition relation V R m:=operator rules (shift_term V) (shift_term R) (shift_term m).
Definition model V R m D:=least (relation V R m) D (Succ V).
Lemma relation_rename V R m f:rename (lift_rename f) (relation V R m)=
 relation (rename_term f V) (rename_term f R) (rename_term f m).
Proof. apply operator_rename. Qed.
Lemma model_rename V R m D f:rename_formula f (model V R m D)=
 model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f D).
Proof. unfold model;rewrite least_rename,relation_rename;reflexivity. Qed.
Definition exists_model G V R m:derives G (BEx (capacity (Succ V))
 (model (shift_term V) (shift_term R) (shift_term m) (Var 0))).
Proof.
 eapply eq_rect_r;[apply (construct_least G (relation V R m) (Succ V)),operator_bounded|].
 unfold ArithmeticPositiveActions.insert;rewrite relation_rename;reflexivity.
Defined.
Definition member G V R m D n t u (M:derives G (model V R m D))
 (B:derives G (Le (query n t u) V))
 (F:derives G (program_at rules V R m D (Succ V) (query n t u))):derives G (reach V D n t u).
Proof. apply and_intro;[apply successor_monotone;exact B|].
 eapply imp_elim;[eapply use_closed;[exact (least_closed _ _ _ _ M)|apply successor_monotone;exact B]|].
 unfold program_at in F;rewrite instance_formula in F;exact F. Defined.
Definition refl G W R m Z n x (M:derives G (model W R m Z)) (B:derives G (Le (query n x x) W)):derives G (reach W Z n x x).
Proof.
 eapply member;[exact M|exact B|];eapply (ArithmeticRelativeHornConstruction.select_rule 0 rules identity);[reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ (fun i=>match i with 0=>n|_=>x end));[|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity].
 intros [|[|i]] H;[eapply transitive;[exact (call_field G Context [n;x;x] 0)|exact B]|eapply transitive;[exact (call_field G Context [n;x;x] 1)|exact B]|cbn in H;lia].
Defined.
Definition application G V R m Z n f u g v (M:derives G (model V R m Z)) (F:derives G (reach V Z n f g)) (U:derives G (reach V Z n u v))
 (B:derives G (Le (query n (binary TApp f u) (binary TApp g v)) V)):derives G (reach V Z n (binary TApp f u) (binary TApp g v)).
Proof.
 eapply member;[exact M|exact B|];eapply (ArithmeticRelativeHornConstruction.select_rule 3 rules apply_rule);[reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ (fun i=>match i with 0=>n|1=>f|2=>u|3=>g|_=>v end));[|apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity].
 - intros [|[|[|[|[|i]]]]] I;[exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;f;g] 0 F))|exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;f;g] 1 F))|
 exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;u;v] 1 U))|exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;f;g] 2 F))|exact (reflects _ _ _ (field_bound G Z (Succ V) Context [n;u;v] 2 U))|cbn in I;lia].
 - change (derives G (And (inst (query n f g) (ArithmeticHornInstanceSyntax.predicate Z (Succ V))) (And (inst (query n u v) (ArithmeticHornInstanceSyntax.predicate Z (Succ V))) (Eq Zero Zero)))).
   rewrite !ArithmeticHornInstanceSyntax.predicate_inst;apply and_intro;[exact F|apply and_intro;[exact U|apply eq_reflexivity]].
Defined.
Definition beta G V R m H n f u a b U v (M:derives G (model V R m H))
 (F:derives G (reach V H n f (binary TLam a b))) (A:derives G (reach V H n u U))
 (S:derives G (fact R m Substitute [Zero;U;b;v]))
 (B:derives G (Le (query n (binary TApp f u) v) V)):derives G (reach V H n (binary TApp f u) v).
Proof.
 apply (member G V R m H n (binary TApp f u) v M B).
 eapply (ArithmeticRelativeHornConstruction.select_rule 4 rules beta_rule);[reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ (fun i=>match i with
 0=>n|1=>f|2=>u|3=>a|4=>b|5=>U|_=>v end));[|apply eq_reflexivity|apply eq_reflexivity| |].
 - intros [|[|[|[|[|[|[|i]]]]]]] Hi;try (cbn in Hi;lia).
   + apply reflects;exact (field_bound G H (Succ V) Context [n;u;U] 0 A).
   + apply reflects;exact (field_bound G H (Succ V) Context [n;f;binary TLam a b] 1 F).
   + apply reflects;exact (field_bound G H (Succ V) Context [n;u;U] 1 A).
   + eapply transitive;[apply forget_successor,first_bound|];apply reflects;exact (field_bound G H (Succ V) Context [n;f;binary TLam a b] 2 F).
   + eapply transitive;[apply forget_successor,second_bound|];apply reflects;exact (field_bound G H (Succ V) Context [n;f;binary TLam a b] 2 F).
   + apply reflects;exact (field_bound G H (Succ V) Context [n;u;U] 2 A).
   + eapply transitive;[exact (call_field G Context [n;binary TApp f u;v] 2)|exact B].
 - change (derives G (And (inst (query n f (binary TLam a b)) (predicate H (Succ V)))
   (And (inst (query n u U) (predicate H (Succ V))) (Eq Zero Zero)))).
   rewrite !predicate_inst;apply and_intro;[exact F|apply and_intro;[exact A|apply eq_reflexivity]].
 - change (derives G (And (inst (invoke Substitute [Zero;U;b;v]) (predicate R m)) (Eq Zero Zero))).
   rewrite predicate_inst;apply and_intro;[exact S|apply eq_reflexivity].
Defined.
Definition binder G (lambda:bool) V R m H n a b A B (M:derives G (model V R m H))
 (F:derives G (reach V H n a A)) (Y:derives G (reach V H (Succ n) b B))
 (room:derives G (Le (query n (binary (binder_tag lambda) a b) (binary (binder_tag lambda) A B)) V)):
 derives G (reach V H n (binary (binder_tag lambda) a b) (binary (binder_tag lambda) A B)).
Proof.
 apply (member G V R m H _ _ _ M room).
 eapply (ArithmeticRelativeHornConstruction.select_rule (if lambda then 2 else 1) rules (binder_rule (binder_tag lambda)));
 [destruct lambda;reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ (fun i=>match i with 0=>n|1=>a|2=>b|3=>A|_=>B end));
 [|destruct lambda;apply eq_reflexivity|destruct lambda;apply eq_reflexivity| |destruct lambda;apply eq_reflexivity].
 - intros [|[|[|[|[|i]]]]] Hi;try (destruct lambda;cbn in Hi;lia);apply reflects;
   first [exact (field_bound G H (Succ V) Context [n;a;A] 0 F)|exact (field_bound G H (Succ V) Context [n;a;A] 1 F)|
   exact (field_bound G H (Succ V) Context [Succ n;b;B] 1 Y)|exact (field_bound G H (Succ V) Context [n;a;A] 2 F)|
   exact (field_bound G H (Succ V) Context [Succ n;b;B] 2 Y)].
 - destruct lambda;change (derives G (And (inst (query n a A) (predicate H (Succ V)))
   (And (inst (query (Succ n) b B) (predicate H (Succ V))) (Eq Zero Zero))));
   rewrite !predicate_inst;repeat first [exact F|exact Y|apply and_intro|apply eq_reflexivity].
Defined.
End ArithmeticSuperdevelopment.
Print Assumptions ArithmeticSuperdevelopment.exists_model.
Print Assumptions ArithmeticSuperdevelopment.refl.
Print Assumptions ArithmeticSuperdevelopment.application.
Print Assumptions ArithmeticSuperdevelopment.beta.
Print Assumptions ArithmeticSuperdevelopment.binder.
