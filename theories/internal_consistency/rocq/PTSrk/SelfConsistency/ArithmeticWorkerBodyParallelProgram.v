(** One bottom-up parallel development on original annotated terms. A normal
    input is unchanged. The root beta clause uses the original checker
    substitution on the developed operands, including a newly exposed lambda. *)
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
Module ArithmeticWorkerBodyParallelProgram.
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
Definition query n t v:=invoke Context [n;t;v].
Definition normal_rule:=Rule {|head:=query (Var 0) (Var 1) (Var 1);premises:=[
 ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Normal [Var 0;Var 1]];guards:=[]|} 0.
Definition binder_rule tag:=Rule {|head:=query (Var 0) (binary tag (Var 1) (Var 2)) (binary tag (Var 3) (Var 4));
 premises:=[query (Var 0) (Var 1) (Var 3);query (Succ (Var 0)) (Var 2) (Var 4)];guards:=[]|} 2.
Inductive rigid_shape:=SortHead|VariableHead|ProductHead|ApplicationHead.
Definition rigid shape a b:=match shape with
 |SortHead=>unary TSort a|VariableHead=>unary TVar a|ProductHead=>binary TPi a b|ApplicationHead=>binary TApp a b end.
Definition rigid_rule shape:=
 let F:=rigid shape (Var 4) (Var 5) in
 Rule {|head:=query (Var 0) (binary TApp (Var 1) (Var 2)) (binary TApp F (Var 3));
 premises:=[query (Var 0) (Var 1) F;query (Var 0) (Var 2) (Var 3)];guards:=[]|} 2.
Definition beta_rule:=Rule {|head:=query (Var 0) (binary TApp (Var 1) (Var 2)) (Var 6);
 premises:=[query (Var 0) (Var 1) (binary TLam (Var 3) (Var 4));query (Var 0) (Var 2) (Var 5);
 invoke Substitute [Zero;Var 5;Var 4;Var 6]];guards:=[]|} 2.
Definition structural:=[binder_rule TPi;binder_rule TLam;rigid_rule SortHead;rigid_rule VariableHead;
 rigid_rule ProductHead;rigid_rule ApplicationHead;beta_rule].
Definition relation V R m T d:=Either (operator [normal_rule] (shift_term V) (shift_term T) (shift_term d))
 (operator structural (shift_term V) (shift_term R) (shift_term m)).
Definition model V R m T d H:=least (relation V R m T d) H (Succ V).
Definition pass V H n t u:=fact H (Succ V) Context [n;t;u].
Lemma relation_rename V R m T d f : rename (lift_rename f) (relation V R m T d)=
 relation (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f d).
Proof. unfold relation;cbn [rename];rewrite !operator_rename;reflexivity. Qed.
Lemma model_rename V R m T d H f : rename_formula f (model V R m T d H)=
 model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f d) (rename_term f H).
Proof. unfold model;rewrite least_rename,relation_rename;reflexivity. Qed.
Lemma pass_rename V H n t u f:rename_formula f (pass V H n t u)=
 pass (rename_term f V) (rename_term f H) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold pass;rewrite fact_rename;reflexivity. Qed.
Lemma pass_subst V H n t u f:subst_formula f (pass V H n t u)=
 pass (subst_term f V) (subst_term f H) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold pass;rewrite fact_subst;reflexivity. Qed.
Definition exists_model G V R m T d:derives G (BEx (capacity (Succ V))
 (model (shift_term V) (shift_term R) (shift_term m) (shift_term T) (shift_term d) (Var 0))).
Proof. eapply eq_rect_r;[apply (construct_least G (relation V R m T d) (Succ V));unfold relation;constructor;apply operator_bounded|].
 unfold ArithmeticPositiveActions.insert;rewrite relation_rename;reflexivity. Defined.

Definition member_from_closed G V R m T d H n t u (M:derives G (closed (relation V R m T d) H (Succ V))) (B:derives G (Le (query n t u) V))
 (K:derives G (Or (program_at [normal_rule] V T d H (Succ V) (query n t u))
 (program_at structural V R m H (Succ V) (query n t u)))):derives G (pass V H n t u).
Proof.
 apply and_intro;[apply successor_monotone;exact B|].
 eapply imp_elim;[eapply use_closed;[exact M|apply successor_monotone;exact B]|].
 unfold relation,program_at in *;rewrite !ArithmeticHornClosureLaws.instance_formula in K;exact K.
Defined.
Definition member_from G V R m T d H n t u (M:derives G (model V R m T d H)) (B:derives G (Le (query n t u) V))
 (K:derives G (Or (program_at [normal_rule] V T d H (Succ V) (query n t u))
 (program_at structural V R m H (Succ V) (query n t u)))):derives G (pass V H n t u).
Proof. exact (member_from_closed G V R m T d H n t u (least_closed _ _ _ _ M) B K). Defined.
Definition fixed G V R m T d H n t (M:derives G (model V R m T d H))
 (N:derives G (ArithmeticNormalizedFacts.fact T d ArithmeticNormalizedProgram.Normal [n;t]))
 (B:derives G (Le (query n t t) V)):derives G (pass V H n t t).
Proof.
 apply (member_from G V R m T d H n t t M B),or_left.
 eapply (ArithmeticRelativeHornConstruction.select_rule 0 [normal_rule] normal_rule);[reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ (fun i=>match i with 0=>n|_=>t end));
 [|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|].
 - intros [|[|i]] Hi;try (cbn in Hi;lia).
   + eapply transitive;[exact (call_field G Context [n;t;t] 0)|exact B].
   + eapply transitive;[exact (call_field G Context [n;t;t] 1)|exact B].
 - change (derives G (And (inst (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Normal [n;t]) (predicate T d)) (Eq Zero Zero))).
   rewrite predicate_inst;apply and_intro;[exact N|apply eq_reflexivity].
Defined.

Definition beta_closed G V R m T d H n f u a b U v (M:derives G (closed (relation V R m T d) H (Succ V)))
 (F:derives G (pass V H n f (binary TLam a b))) (A:derives G (pass V H n u U))
 (S:derives G (fact R m Substitute [Zero;U;b;v]))
 (B:derives G (Le (query n (binary TApp f u) v) V)):derives G (pass V H n (binary TApp f u) v).
Proof.
 apply (member_from_closed G V R m T d H n (binary TApp f u) v M B),or_right.
 eapply (ArithmeticRelativeHornConstruction.select_rule 6 structural beta_rule);[reflexivity|].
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
Definition beta G V R m T d H n f u a b U v (M:derives G (model V R m T d H))
 (F:derives G (pass V H n f (binary TLam a b))) (A:derives G (pass V H n u U))
 (S:derives G (fact R m Substitute [Zero;U;b;v]))
 (B:derives G (Le (query n (binary TApp f u) v) V)):derives G (pass V H n (binary TApp f u) v).
Proof. exact (beta_closed G V R m T d H n f u a b U v (least_closed _ _ _ _ M) F A S B). Defined.

Definition binder_tag (lambda:bool):=if lambda then TLam else TPi.
Definition binder_closed G (lambda:bool) V R m T d H n a b A B (M:derives G (closed (relation V R m T d) H (Succ V)))
 (F:derives G (pass V H n a A)) (Y:derives G (pass V H (Succ n) b B))
 (room:derives G (Le (query n (binary (binder_tag lambda) a b) (binary (binder_tag lambda) A B)) V)):
 derives G (pass V H n (binary (binder_tag lambda) a b) (binary (binder_tag lambda) A B)).
Proof.
 apply (member_from_closed G V R m T d H _ _ _ M room),or_right.
 eapply (ArithmeticRelativeHornConstruction.select_rule (if lambda then 1 else 0) structural (binder_rule (binder_tag lambda)));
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
Definition binder G (lambda:bool) V R m T d H n a b A B (M:derives G (model V R m T d H))
 (F:derives G (pass V H n a A)) (Y:derives G (pass V H (Succ n) b B))
 (room:derives G (Le (query n (binary (binder_tag lambda) a b) (binary (binder_tag lambda) A B)) V)):
 derives G (pass V H n (binary (binder_tag lambda) a b) (binary (binder_tag lambda) A B)).
Proof. exact (binder_closed G lambda V R m T d H n a b A B (least_closed _ _ _ _ M) F Y room). Defined.

Definition rigid_index shape:=match shape with SortHead=>2|VariableHead=>3|ProductHead=>4|ApplicationHead=>5 end.
Definition neutral G shape V R m T d H n f u a b U (M:derives G (model V R m T d H))
 (F:derives G (pass V H n f (rigid shape a b))) (Y:derives G (pass V H n u U))
 (room:derives G (Le (query n (binary TApp f u) (binary TApp (rigid shape a b) U)) V)):
 derives G (pass V H n (binary TApp f u) (binary TApp (rigid shape a b) U)).
Proof.
 apply (member_from G V R m T d H _ _ _ M room),or_right.
 eapply (ArithmeticRelativeHornConstruction.select_rule (rigid_index shape) structural (rigid_rule shape));[destruct shape;reflexivity|].
 eapply (ArithmeticRelativeHornConstruction.rule_instance _ _ _ _ _ _ _ (fun i=>match i with 0=>n|1=>f|2=>u|3=>U|4=>a|_=>b end));
 [|destruct shape;apply eq_reflexivity|destruct shape;apply eq_reflexivity| |destruct shape;apply eq_reflexivity].
 - pose proof (reflects _ _ _ (field_bound G H (Succ V) Context [n;f;rigid shape a b] 2 F)) as HF.
   intros [|[|[|[|[|[|i]]]]]] Hi;try (destruct shape;cbn in Hi;lia);
   try (apply reflects;first [exact (field_bound G H (Succ V) Context [n;f;rigid shape a b] 0 F)|
      exact (field_bound G H (Succ V) Context [n;f;rigid shape a b] 1 F)|exact (field_bound G H (Succ V) Context [n;u;U] 1 Y)|
      exact (field_bound G H (Succ V) Context [n;u;U] 2 Y)]).
   + destruct shape;cbn [rigid] in HF; first [eapply transitive;[apply forget_successor,first_bound|exact HF]|eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|exact HF]].
   + destruct shape;try (cbn in Hi;lia);cbn [rigid] in HF; (eapply transitive;[apply forget_successor,second_bound|exact HF]).
 - destruct shape;match type of F with derives _ (pass _ _ _ _ ?z) => change (derives G (And (inst (query n f z) (predicate H (Succ V)))
   (And (inst (query n u U) (predicate H (Succ V))) (Eq Zero Zero)))) end;
   rewrite !predicate_inst;repeat first [exact F|exact Y|apply and_intro|apply eq_reflexivity].
Defined.
End ArithmeticWorkerBodyParallelProgram.
Print Assumptions ArithmeticWorkerBodyParallelProgram.exists_model.
Print Assumptions ArithmeticWorkerBodyParallelProgram.fixed.
Print Assumptions ArithmeticWorkerBodyParallelProgram.beta.
Print Assumptions ArithmeticWorkerBodyParallelProgram.binder.
Print Assumptions ArithmeticWorkerBodyParallelProgram.neutral.
