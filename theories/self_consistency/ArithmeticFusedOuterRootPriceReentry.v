(** Upper tower charge for the actual reentry reserve. The largest
    hard-coded iterations are measured once in the existing readback proofs. *)
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticProjectedBinderHeight ArithmeticTypedSourceReadbackHeight
 ArithmeticNeutralSquareHeights ArithmeticElementaryForwardSyntax ArithmeticFixedStandardReadback
 ArithmeticFusedReentryCarrier ArithmeticFusedFutureObserverChoice.
Module ArithmeticFusedOuterRootPriceReentry.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Opaque iterate height.
Ltac2 seed cache k bound witness :=
 let index:=eval hnf in $k in lazy_match! index with
 | height ?t=>cache.(contents):=(t,bound,witness)::cache.(contents) end.
Lemma target_height:height (ArithmeticFusedReentryCarrier.target (Var 0))=2806.
Proof.
 let cache:={contents:=[]} in
 seed cache constr:(ArithmeticFixedStandardReadback.fixed_height) constr:(552) constr:(ArithmeticProjectedBinderHeight.readback_cost);
 seed cache constr:(ArithmeticElementaryForwardSyntax.fixed_height) constr:(1706) constr:(ArithmeticNeutralSquareHeights.forward);
 let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates constr:(ArithmeticFusedReentryCarrier.target (Var 0)) cache in exact $p.
Qed.
Definition pay G x:derives G (Le (ArithmeticFusedFutureObserverChoice.replay_reserve x) (iterate 3364 x)).
Proof.
 ltac1:(pose proof (expression_bound (ArithmeticFusedReentryCarrier.target (Var 0)) G (fun _=>x) x (fun _=>reflexive G x)) as h;
 rewrite ArithmeticFusedReentryCarrier.target_sub,target_height in h;
 change (iterate 3364 x) with (iterate (558+2806) x);rewrite iterate_add;apply monotone;exact h).
Defined.
End ArithmeticFusedOuterRootPriceReentry.
Print Assumptions ArithmeticFusedOuterRootPriceReentry.pay.
