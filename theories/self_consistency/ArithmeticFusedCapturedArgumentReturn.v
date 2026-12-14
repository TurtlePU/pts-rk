(** A captured body that selects its newest argument returns the same graded
    subject and classifier, including when the argument is a neutral application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryProgram ArithmeticHereditaryInversion ArithmeticRelativeHornActions ArithmeticRelativeHornArguments
 ArithmeticRelativeHornCases ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTreeDeductions
 ArithmeticNaturalFunctionality ArithmeticNaturalInjectivity ArithmeticEnvironmentLookupViews ArithmeticTypedEnvironmentSyntax
 ArithmeticCallCongruence ArithmeticTypingOffsetParameters ArithmeticWorkerConstructionSetup ArithmeticTypingFunctionality ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedMemory
 ArithmeticFusedCapturedNumerics ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedResidualResult ArithmeticFusedResidualVariable ArithmeticFusedResidualObservation ArithmeticFusedInsertionPaths.
Module ArithmeticFusedCapturedArgumentReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).

Definition zero_index G K i (model:derives G (conditions K))
 (num:derives G (fact (syntax_table K) (Succ (syntax_bound K)) Natural [nc 0;i])) : derives G (Eq i Zero).
Proof.
 eapply or_elim;[exact (ArithmeticNaturalFunctionality.natural_view G _ _ _ _ _ (original_model _ _ model) num)|eapply and_right;apply here|].
 apply false_elim;eapply ArithmeticNaturalFunctionality.positive_zero;[apply under;apply original_model;exact model|apply here].
Defined.
Definition zero_code G P a (model:derives G (conditions P))
 (num:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;Zero])) : derives G (Eq a (nc 0)).
Proof.
 eapply or_elim;[exact (ArithmeticNaturalFunctionality.natural_view G _ _ _ _ _ (original_model _ _ model) num)|eapply and_left;apply here|].
 apply false_elim;eapply ArithmeticNaturalInjectivity.positive_value_zero;[apply under;apply original_model;exact model|apply here].
Defined.

(** Inverting the replacement yields the actual lookup, even when the
    environment contains large terms. No new lookup row is constructed. *)
Definition lookup G K r n E u y (model:derives G (conditions K))
 (out:derives G (replaced K r n (ext E u) (var (nc 0)) y)):derives G (Eq u y).
Proof.
 pose proof (push 6 (worker_bound K) G _ model) as mk;unfold raise in mk;rewrite conditions_rename in mk.
 eapply run;[|exact (ArithmeticHereditaryInversion.replace_invert G TVar _ _ _ _ _ r n (ext E u) (nc 0) y
   (worker_model G K model) out)].
 split;[|exact tt]. unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?J _=>
  let ls:=constr:([Var 0;Var 1;Var 2;var (Var 3);Var 5]) in
  let xs:=constr:([r;n;ext E u;var (nc 0);y]) in
  let arg:=constr:(argument J replace_variable (syntax_table K) (Succ (syntax_bound K)) (worker_table K) (Succ (worker_bound K)) (slot Replace) ls xs) in
  pose proof (arg 2 eq_refl (here _ _)) as he;pose proof (arg 3 eq_refl (here _ _)) as ha;pose proof (arg 4 eq_refl (here _ _)) as hy;
  pose proof (recursive_premise J replace_variable (syntax_table K) (Succ (syntax_bound K)) (worker_table K) (Succ (worker_bound K))
    (query Replace xs) 0 (slot EnvGet) [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as get0;
  pose proof (external_premise J replace_variable (syntax_table K) (Succ (syntax_bound K)) (worker_table K) (Succ (worker_bound K))
    (query Replace xs) 0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as num0 end.
 cbn [nth] in ha,he,hy;unfold up in ha,he;rewrite ArithmeticArgumentPruning.unary_rename in ha;rewrite ArithmeticBinaryConstructors.binary_rename in he.
 pose proof (ArithmeticTreeDeductions.unary_injective _ TVar _ _ ha) as ea.
 match goal with |-derives ?J _=>
  assert (num:derives J (fact (up 6 (syntax_table K)) (Succ (up 6 (syntax_bound K))) Natural [nc 0;Var 4])) by
   (eapply ArithmeticFactTransport.transport;[|exact num0];split;[exact ea|split;[apply eq_reflexivity|exact tt]]);
  pose proof (zero_index J (up_parameters 6 K) (Var 4) (under _ _ _ mk) num) as ix;
  assert (get:derives J (fact (up 6 (worker_table K)) (Succ (up 6 (worker_bound K))) (slot EnvGet)
     [ext (up 6 E) (up 6 u);Zero;Var 5])) by
   (eapply ArithmeticFactTransport.transport;[|exact get0];split;[exact he|split;[exact ix|split;[apply eq_reflexivity|exact tt]]]);
  pose proof (ArithmeticEnvironmentLookupViews.zero_value J _ _ _ _ _ (up 6 E) (up 6 u) (Var 5)
    (worker_model _ (up_parameters 6 K) (under _ _ _ mk)) get) as value end.
 eapply transitivity;[apply symmetry;exact value|exact hy].
Defined.

Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation point s v seed g:= (ArithmeticFusedResidualResult.point (local s v) (worlds s v) seed g).
Local Abbreviation terminal s v seed g t A:=(ArithmeticFusedResidualObservation.validity (worlds s v) seed g (node Zero (depth v) (context v) t A)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Section Body.
Variables (G:list formula) (O:parameters) (s:setup) (v:frame) (P Q:ArithmeticTypingOffsetParameters.parameters).
Variables (m q clock k C E u a B b r y V seed g arg T X:term).
Variables (started:derives G (start s v)) (argument:derives G (point s v seed g arg T u X)).
Definition result (index:derives G (Eq a (nc 0)))
 (answer:derives G (ArithmeticFusedCapturedMemory.answer_point O (K s) (interpretation s) P Q m q clock
   k C (depth v) (context v) (ext E u) (var a) B b r y V)):
 derives G (And (Eq u y) (And (Eq X V) (terminal s v seed g y V))).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ answer))) as pair.
 assert (out:derives G (replaced (K s) Zero (depth v) (ext E u) (var (nc 0)) y)).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ pair)].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|split;[apply eq_reflexivity|exact tt]]]]].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact index]. }
 pose proof (lookup G (K s) Zero (depth v) E u y (ArithmeticFusedCapturedNumerics.worker_conditions G s v started) out) as value.
 pose proof (ArithmeticFusedFutureGuardedCompletion.target_model G s v started) as model.
 assert (old:derives G (typing (interpretation s) (depth v) (context v) u X)) by
   (field (and_left _ _ _ (and_left _ _ _ argument))).
 assert (retyped:derives G (typing (interpretation s) (depth v) (context v) y X)).
 { eapply ArithmeticFactTransport.transport;[|exact old];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact value|split;[apply eq_reflexivity|exact tt]]]]. }
 pose proof (ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _
   (original_model _ _ model) (normal_model _ _ model) retyped (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pair)))) as types.
 apply and_intro;[exact value|apply and_intro;[exact types|]].
 eapply (ArithmeticFusedResidualVariable.move_root _ (worlds s v) seed g (depth v) (context v) u X);
 [apply eq_reflexivity|exact value|exact types|exact (and_right _ _ _ (and_right _ _ _ argument))].
Defined.
Definition numeral_result (observer:parameters) (model:derives G (conditions observer))
 (num:derives G (fact (syntax_table observer) (Succ (syntax_bound observer)) Natural [a;Zero]))
 (answer:derives G (ArithmeticFusedCapturedMemory.answer_point O (K s) (interpretation s) P Q m q clock
   k C (depth v) (context v) (ext E u) (var a) B b r y V)):
 derives G (And (Eq u y) (And (Eq X V) (terminal s v seed g y V))).
Proof. exact (result (zero_code G observer a model num) answer). Defined.
End Body.
End ArithmeticFusedCapturedArgumentReturn.
Print Assumptions ArithmeticFusedCapturedArgumentReturn.lookup.
Print Assumptions ArithmeticFusedCapturedArgumentReturn.result.
Print Assumptions ArithmeticFusedCapturedArgumentReturn.numeral_result.
