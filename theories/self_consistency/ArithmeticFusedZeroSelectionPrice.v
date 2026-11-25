(** Data cost of the complete rank-zero row. Neither the target typing
    observer, the local worker tables nor any selected helper table enters
    this bound on the two returned term codes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticTypedModelSyntax ArithmeticFusedOffsetObserver ArithmeticScopeCarrier ArithmeticRawNormalRecoverySyntax
 ArithmeticHereditaryNormalSetup ArithmeticUniformRawReplacement ArithmeticFusedZeroBinderPrice ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroSelection
 ArithmeticTowerFixedIteration ArithmeticBoundedDigits ArithmeticTowerSyntax.
Module ArithmeticFusedZeroSelectionPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition origin_formula s h:=ArithmeticFusedZeroSelection.sum [ArithmeticFusedOffsetObserver.floor;s;ArithmeticScopeCarrier.scope_limit h;
 ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit h)].
Definition entry_formula:=ArithmeticFusedZeroSelection.sum [origin_formula (Var 0) (Var 1);Var 1;Var 2;Var 3;Var 4].
Definition fields O k n E i:=match i with 0=>syntax_bound O|1=>normal_bound O|2=>k|3=>n|_=>E end.
Lemma template O k n E:subst_term (fields O k n E) entry_formula=ArithmeticFusedZeroSelection.entry O k n E.
Proof. unfold entry_formula,origin_formula,ArithmeticFusedZeroSelection.entry,ArithmeticFusedZeroSelection.old,ArithmeticFusedZeroSelection.sum;cbn [fold_right subst_term];
 rewrite !ArithmeticScopeCarrier.scope_limit_subst,ArithmeticRawNormalRecoverySyntax.limit_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Definition data_height:=height entry_formula.
Definition cost:=330+data_height.
Definition price G O k n E w (OS:derives G (Le (syntax_bound O) w)) (ON:derives G (Le (normal_bound O) w))
 (BK:derives G (Le k w)) (BN:derives G (Le n w)) (BE:derives G (Le E w)):
 derives G (Le (ArithmeticFusedZeroSelection.width O k n E) (iterate cost w)).
Proof.
 assert (H:forall i,derives G (Le (fields O k n E i) w)) by (intros [|[|[|[|i]]]];assumption).
 pose proof (expression_bound entry_formula G (fields O k n E) w H) as M;rewrite template in M.
 unfold cost;rewrite iterate_add.
 unfold ArithmeticFusedZeroSelection.width;change (derives G (Le (ArithmeticUniformRawReplacement.size
 (ArithmeticFusedZeroBinderBudget.data (ArithmeticFusedZeroSelection.entry O k n E) (normal_bound O)))
 (iterate (304+26) (iterate data_height w)))).
 rewrite iterate_add;apply ArithmeticFusedZeroBinderPrice.size_bound.
 apply (ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticFusedZeroBinderPrice.data_subst ArithmeticFusedZeroBinderPrice.data_height);[exact M|eapply transitive;[exact ON|apply increasing]].
Defined.
Definition at_digit G O k n E w W h M b T i (OS:derives G (Le (syntax_bound O) w)) (ON:derives G (Le (normal_bound O) w))
 (BK:derives G (Le k w)) (BN:derives G (Le n w)) (BE:derives G (Le E w)) (S:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HI:derives G (Le (ArithmeticTowerFixedIteration.advance cost i) h)) (F:derives G (ArithmeticBoundedDigits.digitF T b i w))
 (J:derives G (ArithmeticBoundedDigits.digitF T b (ArithmeticTowerFixedIteration.advance cost i) W)):derives G (Le (ArithmeticFusedZeroSelection.width O k n E) W).
Proof. eapply right_equality;[apply ArithmeticEquality.symmetry;exact (ArithmeticTowerFixedIteration.repeated cost G h M b T i W w S HI J F)|eapply price;assumption]. Defined.
End ArithmeticFusedZeroSelectionPrice.
Compute ArithmeticFusedZeroSelectionPrice.cost.
Print Assumptions ArithmeticFusedZeroSelectionPrice.at_digit.
