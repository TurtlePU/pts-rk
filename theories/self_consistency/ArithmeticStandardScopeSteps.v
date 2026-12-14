(** Original source scope from target scope and actual standard reduction.
    The head-path source is reconstructed, including both annotated fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticHornProofs ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticHeadPathScope ArithmeticReadbackScopeBounds
 ArithmeticScopeConstructors ArithmeticScopeViews ArithmeticStandardProgram ArithmeticStandardZero ArithmeticStandardScopeSyntax.
Module ArithmeticStandardScopeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticStandardScopeSyntax.ArithmeticStandardScopeSyntax.
Definition rule q:=ArithmeticStandardProgram.binary_rule (tag q) (match q with AppNode=>false|_=>true end).
Lemma rule_size q : local_count (body (rule q))=9.
Proof. apply ArithmeticStandardZero.binary_size. Qed.
Lemma depth q n : (if match q with AppNode=>false|_=>true end then Succ n else n)=next q n.
Proof. destruct q;reflexivity. Qed.
Definition leaf_branch G V S P H N T B R W U tag n t j u
 (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (HC:derives G (Le (ArithmeticReadbackScopeBounds.limit B N) W))
 (HS:derives G (fact U (Succ W) Scope [n;u])) :
 branch (ArithmeticStandardProgram.leaf tag) G V H (Succ P) S (Succ V)
 (ArithmeticStandardProgram.query n t j u) (fact U (Succ W) Scope [n;t]).
Proof.
 pose proof (push 4 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 4 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
 pose proof (push 4 V G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (push 4 V G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (push 4 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticReadbackScopeBounds.limit_rename in PC.
 pose proof (push 4 V G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 unfold branch;rewrite ArithmeticStandardZero.leaf_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticStandardProgram.leaf tag) H (Succ P) S (Succ V) Context
 [Var 0;Var 1;Var 2;unary tag (Var 3)] [n;t;j;u] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C (ArithmeticStandardProgram.leaf tag) H (Succ P) S (Succ V) Context
 [Var 0;Var 1;Var 2;unary tag (Var 3)] [n;t;j;u] 1 eq_refl (here _ _)) as HI;
 pose proof (argument C (ArithmeticStandardProgram.leaf tag) H (Succ P) S (Succ V) Context
 [Var 0;Var 1;Var 2;unary tag (Var 3)] [n;t;j;u] 2 eq_refl (here _ _)) as HJ;
 pose proof (argument C (ArithmeticStandardProgram.leaf tag) H (Succ P) S (Succ V) Context
 [Var 0;Var 1;Var 2;unary tag (Var 3)] [n;t;j;u] 3 eq_refl (here _ _)) as HO;
 pose proof (external_premise C (ArithmeticStandardProgram.leaf tag) H (Succ P) S (Succ V)
 (ArithmeticStandardProgram.query n t j u) 0 Context [Var 0;Var 1;Var 2;unary tag (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite ArithmeticStandardZero.leaf_size in HN,HI,HJ,HO,PATH.
 eapply ArithmeticHeadPathScope.source_scope;
 [apply under;exact PR|apply under;exact PU|apply under;exact PT|apply under;exact PH|apply under;exact PC| |apply under;exact PS].
 eapply transport;[|exact PATH].
 split;[exact HN|split;[exact HI|split;[exact HJ|split;[exact HO|exact tt]]]].
Defined.
Definition node_branch G q V S P H N T B R W U n t j u
 (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (HC:derives G (Le (ArithmeticReadbackScopeBounds.limit B N) W))
 (HB:derives G (Le (ArithmeticReadbackScopeBounds.limit Zero P) W))
 (HP:derives G (before (property V S W U) u))
 (HS:derives G (fact U (Succ W) Scope [n;u])) :
 branch (rule q) G V H (Succ P) S (Succ V) (ArithmeticStandardProgram.query n t j u)
 (fact U (Succ W) Scope [n;t]).
Proof.
 pose proof (push 9 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 9 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
 pose proof (push 9 V G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (push 9 V G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (push 9 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticReadbackScopeBounds.limit_rename in PC.
 pose proof (push 9 V G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite ArithmeticReadbackScopeBounds.limit_rename in PB;cbn [rename_term] in PB.
 pose proof (push 9 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 9 V G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 unfold branch;rewrite rule_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (rule q) H (Succ P) S (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C (rule q) H (Succ P) S (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 1 eq_refl (here _ _)) as HI;
 pose proof (argument C (rule q) H (Succ P) S (Succ V) Context
 [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C (rule q) H (Succ P) S (Succ V) (ArithmeticStandardProgram.query n t j u) 0 Context
 [Var 0;Var 5;Var 3;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as LEFT;
 pose proof (recursive_premise C (rule q) H (Succ P) S (Succ V) (ArithmeticStandardProgram.query n t j u) 1 Context
 [next q (Var 0);Var 6;Var 4;Var 8] ltac:(cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as RIGHT;
 pose proof (external_premise C (rule q) H (Succ P) S (Succ V) (ArithmeticStandardProgram.query n t j u) 0 Context
 [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] ltac:(cbn;lia) eq_refl (here _ _)) as PATH
 end.
 rewrite rule_size in HN,HI,HO,LEFT,RIGHT,PATH.
 match goal with |-derives ?C _=>assert (CHILDREN:derives C
 (And (fact (up 9 U) (Succ (up 9 W)) Scope [Var 0;Var 7])
 (fact (up 9 U) (Succ (up 9 W)) Scope [next q (Var 0);Var 8]))) end.
 { eapply ArithmeticScopeViews.node_children;[apply under;exact PU|].
   eapply two_equal;[apply symmetry;exact HN|apply symmetry;exact HO|apply under;exact PS]. }
 eapply two_equal;[exact HN|exact HI|].
 eapply ArithmeticHeadPathScope.source_scope;
 [apply under;exact PR|apply under;exact PU|apply under;exact PT|apply under;exact PH|apply under;exact PC|exact PATH|].
 eapply (ArithmeticScopeConstructors.node _ q);[apply under;exact PU| | |].
 - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HO|apply first_bound]]|exact LEFT|eapply and_left;exact CHILDREN].
 - eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HO|apply second_bound]]|exact RIGHT|eapply and_right;exact CHILDREN].
 - eapply ArithmeticReadbackScopeBounds.field_head;[apply under;exact PB|apply reflects|apply reflects];
   first [exact (field_bound _ (up 9 H) (Succ (up 9 P)) Context [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] 0 PATH)
   |exact (field_bound _ (up 9 H) (Succ (up 9 P)) Context [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] 3 PATH)].
Defined.
End ArithmeticStandardScopeSteps.
Print Assumptions ArithmeticStandardScopeSteps.leaf_branch.
Print Assumptions ArithmeticStandardScopeSteps.node_branch.
