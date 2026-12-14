(** Shared literal metadata for trace inversion; both annotated fields and
    the genuine external leaf judgments are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticHornProofs
 ArithmeticNormalizedProgram ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackTraceProgram ArithmeticReadbackTraceConstructors.
Module ArithmeticReadbackTraceCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
 ArithmeticReadbackTraceProgram.ArithmeticReadbackTraceProgram ArithmeticReadbackTraceConstructors.ArithmeticReadbackTraceConstructors.
Definition arguments q:=[Var 0;Var 1;binary (tag q) (Var 2) (Var 3);
 binary (certificate_tag q) (Var 4) (Var 5);binary (tag q) (Var 6) (Var 7)].
Lemma head_exact q : head (body (rule q))=invoke (slot (normal q)) (arguments q).
Proof. destruct q;reflexivity. Qed.
Definition first_premise G q T m H n t (HC:derives G (matrix (rule q) T m H n t)) :
 derives G (ArithmeticCheckerFacts.fact (up 8 H) (up 8 n) (slot (first_normal q)) [Var 0;Var 1;Var 2;Var 4;Var 6]).
Proof. destruct q;lazymatch type of HC with derives _ (matrix ?r _ _ _ _ _) =>
 lazymatch goal with |-derives _ (ArithmeticCheckerFacts.fact _ _ ?o ?args) =>
 exact (recursive_premise G r T m H n t 0 o args ltac:(cbn;lia) eq_refl HC) end end. Defined.
Definition second_premise G q T m H n t (HC:derives G (matrix (rule q) T m H n t)) :
 derives G (ArithmeticCheckerFacts.fact (up 8 H) (up 8 n) (slot true) [Var 0;next q (Var 1);Var 3;Var 5;Var 7]).
Proof. destruct q;lazymatch type of HC with derives _ (matrix ?r _ _ _ _ _) =>
 lazymatch goal with |-derives _ (ArithmeticCheckerFacts.fact _ _ ?o ?args) =>
 exact (recursive_premise G r T m H n t 1 o args ltac:(cbn;lia) eq_refl HC) end end. Defined.
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition leaf_clause (variable:bool):=if variable then variable_rule else sort_rule.
Definition leaf_arguments variable:=[Var 0;Var 1;unary (leaf_tag variable) (Var 2);atom (leaf_tag variable);unary (leaf_tag variable) (Var 2)].
Lemma leaf_size variable : local_count (body (leaf_clause variable))=3.
Proof. destruct variable;reflexivity. Qed.
Lemma leaf_head variable : head (body (leaf_clause variable))=invoke (slot false) (leaf_arguments variable).
Proof. destruct variable;reflexivity. Qed.
Definition leaf_external G variable T m H n t (HC:derives G (matrix (leaf_clause variable) T m H n t)) :
 derives G (ArithmeticCheckerFacts.fact (up 3 T) (up 3 m) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 1;unary (leaf_tag variable) (Var 2);atom (leaf_tag variable);unary (leaf_tag variable) (Var 2)]).
Proof. destruct variable;lazymatch type of HC with derives _ (matrix ?r _ _ _ _ _) =>
 lazymatch goal with |-derives _ (ArithmeticCheckerFacts.fact _ _ ?o ?args) =>
 exact (external_premise G r T m H n t 0 o args ltac:(cbn;lia) eq_refl HC) end end. Defined.
End ArithmeticReadbackTraceCases.
Print Assumptions ArithmeticReadbackTraceCases.first_premise.
Print Assumptions ArithmeticReadbackTraceCases.second_premise.
Print Assumptions ArithmeticReadbackTraceCases.leaf_external.
