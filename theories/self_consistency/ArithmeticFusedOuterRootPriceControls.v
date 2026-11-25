(** Charge the scalar inputs to the high observer at a common cut for the
    source fields and the canonical compact-worker budget. *)
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax
 ArithmeticWorkerConstructionLimits ArithmeticFusedOuterRootPriceArithmetic ArithmeticFusedOuterRootPriceStart
 ArithmeticFusedReentryCarrier ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureBinderChoice
 ArithmeticSupportedLiftNumerics ArithmeticGuardedWorkerRate ArithmeticJointWorkerIteration ArithmeticTreeCodes.
Module ArithmeticFusedOuterRootPriceControls.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Opaque iterate height.
Definition number j:forall G Y,derives G (Le (ArithmeticTreeCodes.numeral j) (iterate j Y)).
Proof. ltac1:(induction j;intros G Y;[apply zero|exact (ArithmeticFusedOuterRootPriceArithmetic.next G Y _ j (IHj G Y))]). Defined.
Definition rate G Y:derives G (Le ArithmeticJointWorkerIteration.rate (iterate 400 Y)).
Proof. ltac1:(rewrite ArithmeticGuardedWorkerRate.numeric;apply number). Defined.
Definition worker k:=ArithmeticWorkerConstructionLimits.instance (ArithmeticTypedModelSyntax.instance k Zero Zero Zero Zero)
 Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero.
Section Controls.
Context (G:list formula) (Y:term) (O:parameters) (k w m B h C D:term)
 (mo:ArithmeticFusedOuterRootPriceStart.model G Y O)
 (bk:derives G (Le k Y))(bw:derives G (Le w Y))(bm:derives G (Le m Y))(bB:derives G (Le B Y))
 (bh:derives G (Le h Y))(bC:derives G (Le C Y))(bD:derives G (Le D Y)).
Let W:=worker k.
Definition base:derives G (Le (ArithmeticFusedReentryCarrier.base O W) (iterate 600 Y)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(Y) constr:(ArithmeticFusedReentryCarrier.base O W) constr:(600)
 ((constr:(k),constr:(0),constr:(bk))::ArithmeticFusedOuterRootPriceStart.fields constr:(O) constr:(mo)).
Defined.
Definition input:derives G (Le (ArithmeticFusedFutureObserverChoice.input O W w m B) (iterate 750 Y)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(Y) constr:(ArithmeticFusedFutureObserverChoice.input O W w m B) constr:(750)
 (List.append [(constr:(k),constr:(0),constr:(bk));(constr:(w),constr:(0),constr:(bw));(constr:(m),constr:(0),constr:(bm));
 (constr:(B),constr:(0),constr:(bB))] (ArithmeticFusedOuterRootPriceStart.fields constr:(O) constr:(mo))).
Defined.
Let l:=ArithmeticFusedFutureBinderChoice.logarithm W C D.
Definition logarithm:derives G (Le l (iterate 250 Y)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(Y) constr:(l) constr:(250)
 [(constr:(k),constr:(0),constr:(bk));(constr:(C),constr:(0),constr:(bC));(constr:(D),constr:(0),constr:(bD))].
Defined.
Let d:=ArithmeticFusedFutureBinderChoice.data W C D h.
Definition data:derives G (Le d (iterate 500 Y)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(Y) constr:(d) constr:(500)
 [(constr:(ArithmeticJointWorkerIteration.rate),constr:(400),constr:(rate G Y));(constr:(ArithmeticFusedFutureBinderChoice.logarithm W C D),constr:(250),constr:(logarithm));(constr:(h),constr:(0),constr:(bh))].
Defined.
Definition raw:derives G (Le (ArithmeticFusedFutureBinderChoice.raw O W C D h) (iterate 1200 Y)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(Y) constr:(ArithmeticFusedFutureBinderChoice.raw O W C D h) constr:(1200)
 [(constr:(ArithmeticJointWorkerIteration.rate),constr:(400),constr:(rate G Y));(constr:(ArithmeticFusedFutureBinderChoice.logarithm W C D),constr:(250),constr:(logarithm));
 (constr:(ArithmeticFusedFutureBinderChoice.base O W),constr:(600),constr:(base));(constr:(h),constr:(0),constr:(bh))].
Defined.
Definition floor:derives G (Le (ArithmeticSupportedLiftNumerics.floor d h) (iterate 800 Y)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(Y) constr:(ArithmeticSupportedLiftNumerics.floor d h) constr:(800)
 [(constr:(d),constr:(500),constr:(data));(constr:(h),constr:(0),constr:(bh))].
Defined.
End Controls.
End ArithmeticFusedOuterRootPriceControls.
Print Assumptions ArithmeticFusedOuterRootPriceControls.raw.
