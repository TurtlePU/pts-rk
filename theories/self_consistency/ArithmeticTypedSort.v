(** Actual sort-case replacement, typing and normality. The three head
    bounds concern actual calls; no external-model carrier inclusion is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticCallBounds ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations ArithmeticNormalEnvironmentBounds
 ArithmeticScopeConstructors ArithmeticNumericConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticTypedSortRule ArithmeticPairDeductions ArithmeticTreeCodes.
Module ArithmeticTypedSort.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition not_lambda G a : derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda (unary TSort a))).
Proof.
 apply imp_intro;eapply eliminate;[|apply here].
 unfold raise;cbn [rename_formula].
 eapply imp_elim;[apply (numeral_distinct (tag_number TSort) (tag_number TLam));discriminate|].
 eapply ArithmeticPairDeductions.first;apply here.
Defined.
Definition scope_head G Q n t (MQ:derives G (conditions Q))
 (BN:derives G (Le n (worker_bound Q))) (BT:derives G (Le t (worker_bound Q))) :
 derives G (Le (invoke Scope [n;t]) (syntax_bound Q)).
Proof.
 eapply transitive;[apply ArithmeticNormalEnvironmentBounds.call_two_mono;[|exact BT]|
  eapply and_left;eapply and_right;exact (capacities G Q MQ)].
 eapply transitive;[exact BN|apply successor_right,extend_right].
Defined.
Definition scope_sort G Q n a v (MQ:derives G (conditions Q))
 (HN:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [a;v]))
 (BN:derives G (Le n (worker_bound Q))) (BT:derives G (Le (unary TSort a) (worker_bound Q))) :
 derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [n;unary TSort a]).
Proof. eapply (ArithmeticScopeConstructors.leaf G false);
 [exact (original_model G Q MQ)|exact HN|apply eq_reflexivity|exact (scope_head G Q n (unary TSort a) MQ BN BT)]. Defined.
Definition construct G P Q r k C n D E a v
 (MQ:derives G (conditions Q))
 (HD:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]))
 (HN:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [a;v]))
 (HA:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;unary TSort a;unary TSort a]) (worker_bound Q)))
 (HZ:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;unary TSort (nc 0);unary TSort (nc 0)]) (worker_bound Q)))
 (HT:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;unary TSort a;unary TSort (nc 0)]) (normal_bound Q))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q (worker_bound Q) (worker_bound Q) (worker_table Q)
 r k C n D E (unary TSort a) (unary TSort (nc 0))).
Proof.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;unary TSort a;unary TSort a] 1 HA) as BN.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;unary TSort a;unary TSort a] 4 HA) as BA.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G Q ArithmeticHereditaryProgram.Replace
 [r;n;E;unary TSort (nc 0);unary TSort (nc 0)] 4 HZ) as BZ.
 pose proof (scope_sort G Q n a v MQ HN BN BA) as SA.
 assert (NZ:derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Natural [nc 0;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact (original_model G Q MQ)|eapply and_left;exact (capacities G Q MQ)]. }
 pose proof (scope_sort G Q n (nc 0) Zero MQ NZ BN BZ) as SZ.
 eapply ArithmeticTypedReplacementSyntax.introduce;[exact BA|exact BZ| | | | |].
 - exact (ArithmeticHereditaryConstructors.replace_sort G _ _ _ _ r n E a (worker_model G Q MQ) SA HA).
 - exact (ArithmeticHereditaryConstructors.replace_sort G _ _ _ _ r n E (nc 0) (worker_model G Q MQ) SZ HZ).
 - exact (ArithmeticTypedSortRule.sort G _ _ _ _ n D a v (original_model G Q MQ) (normal_model G Q MQ) HD HN HT).
 - exact (ArithmeticHereditaryNormalOperations.normal_sort G Q n a MQ BN BA SA).
 - apply imp_intro,imp_intro,false_elim;eapply imp_elim;[apply not_lambda|apply here].
Defined.
End ArithmeticTypedSort.
Print Assumptions ArithmeticTypedSort.construct.

