(** Pay the original 16,384-level cut from the four scalar inputs used
    by the selected destination observer. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedSingleSetup
 ArithmeticFusedOuterRootPriceChoice ArithmeticFusedOuterRootPriceCarriers ArithmeticFusedOuterRootPriceOffset ArithmeticFusedOuterRootNames
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureMapChoice ArithmeticFusedFuturePhysicalAssembly
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticSupportedLiftNumerics.
Module ArithmeticFusedOuterRootPriceCut.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate.
Section Root.
Context (H:ArithmeticTypedSingleSetup.parameters) (n D A E e:term).
Let h:=ArithmeticFusedOuterRootNames.horizon H e.
Let w:=ArithmeticFusedOuterRootPriceCarriers.wide H n E e.
Let m:=ArithmeticFusedFutureMapChoice.visible w h.
Let c:=ArithmeticFusedFuturePhysicalAssembly.credit_limit m.
Let K:=ArithmeticFusedOuterRootPriceCarriers.bare w h.
Let O:=ArithmeticTypedSingleSetup.new_source H.
Let C:=binary GExtend D A.
Let d:=ArithmeticFusedFutureBinderChoice.data K C D h.
Definition input:=ArithmeticFusedFutureObserverChoice.input_at O K w m c h d.
Definition raw:=ArithmeticFusedFutureBinderChoice.raw O K C D h.
Definition floor:=ArithmeticSupportedLiftNumerics.floor d h.
Definition pay G W maps a R N q U I B
 (paid:ArithmeticFusedOuterRootPriceChoice.priced
  (ArithmeticFusedFutureLiftedBudget.width (ArithmeticFusedOuterRootNames.basis H n E e R N q U I) h) h W)
 (bi:derives G (Le input (tower 15655 B))) (bh:derives G (Le h (tower 15655 B)))
 (br:derives G (Le raw (tower 15655 B))) (bf:derives G (Le floor (tower 15655 B))):
 let P:=ArithmeticFusedFutureFrameEntries.interpretation (ArithmeticFusedOuterRootNames.physical_root H n D A E e W maps a R N q U I) in
 derives G (And (Le (syntax_bound P) (tower 16384 B)) (Le (normal_bound P) (tower 16384 B))).
Proof.
 destruct (ArithmeticFusedOuterRootPriceCarriers.root H n D A E e W maps a R N q U I paid) as [eqs eqn].
 cbv zeta in eqs,eqn |- *;rewrite eqs,eqn.
 change (tower 16384 B) with (tower (729+15655) B).
 rewrite ArithmeticTermTowerBounds.iterate_add.
 exact (ArithmeticFusedOuterRootPriceOffset.pay G input h raw floor (tower 15655 B) bi bh br bf).
Defined.
End Root.
End ArithmeticFusedOuterRootPriceCut.
Print Assumptions ArithmeticFusedOuterRootPriceCut.pay.
