(** Price the outer source carrier before the final offset construction.
    Both the replay reserve and the context/scope anchor use this same
    observer. *)
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticTermTowerBounds ArithmeticFusedReentryCarrier ArithmeticFusedFutureObserverChoice
 ArithmeticFusedOuterRootPriceReentry ArithmeticFusedOuterRootPriceArithmetic.
Module ArithmeticFusedOuterRootPriceInput.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Opaque iterate height.
Section Scalar.
Context (G:list formula) (X:term) (O:ArithmeticHereditaryNormalSetup.parameters) (W:ArithmeticWorkerConstructionSetup.parameters) (w m B h d:term).
Let component:=ArithmeticFusedFutureObserverChoice.input O W w m B.
Let base:=ArithmeticFusedReentryCarrier.base O W.
Let replay:=ArithmeticFusedFutureObserverChoice.reentry O W w m B h d.
Context (bi:derives G (Le component X)) (bc:derives G (Le base X))
 (bh:derives G (Le h X)) (bw:derives G (Le w X)) (bd:derives G (Le d X)).
Definition quoted:derives G (Le replay (iterate 240 X)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(replay) constr:(240)
 [(constr:(ArithmeticFusedFutureObserverChoice.input O W w m B),constr:(0),constr:(bi));
  (constr:(ArithmeticFusedReentryCarrier.base O W),constr:(0),constr:(bc));(constr:(h),constr:(0),constr:(bh));
  (constr:(d),constr:(0),constr:(bd))].
Defined.
Definition reserved:derives G (Le (ArithmeticFusedFutureObserverChoice.replay_reserve replay) (iterate 3604 X)).
Proof. ltac1:(change (iterate 3604 X) with (iterate (3364+240) X);rewrite iterate_add;
 eapply transitive;[apply ArithmeticFusedOuterRootPriceReentry.pay|apply monotone;exact quoted]). Defined.
Definition pay:derives G (Le (ArithmeticFusedFutureObserverChoice.input_at O W w m B h d) (iterate 3610 X)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(ArithmeticFusedFutureObserverChoice.input_at O W w m B h d)
 constr:(3610) [(constr:(ArithmeticFusedFutureObserverChoice.input O W w m B),constr:(0),constr:(bi));
  (constr:(ArithmeticFusedFutureObserverChoice.replay_reserve (ArithmeticFusedFutureObserverChoice.reentry O W w m B h d)),constr:(3604),constr:(reserved));
  (constr:(h),constr:(0),constr:(bh));(constr:(w),constr:(0),constr:(bw));(constr:(d),constr:(0),constr:(bd))].
Defined.
End Scalar.
End ArithmeticFusedOuterRootPriceInput.
Print Assumptions ArithmeticFusedOuterRootPriceInput.pay.
