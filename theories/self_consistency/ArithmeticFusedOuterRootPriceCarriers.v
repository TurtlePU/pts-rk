(** Numerical projections of the chosen physical root. Forgetting all
    table witnesses preserves the original destination checker capacities. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram ElementaryArithmeticSyntax ArithmeticHereditaryNormalSetup
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionLimits ArithmeticHereditaryNaturalitySetup ArithmeticTypedSingleSetup
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureLiftedBudget
 ArithmeticFusedFutureMapChoice ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFuturePhysicalRoot ArithmeticFusedFuturePhysicalChild
 ArithmeticFusedOuterRootNames ArithmeticFusedReentryCarrier ArithmeticFusedFutureFrameEntries ArithmeticFusedOuterRootPriceChoice
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetLimits ArithmeticSupportedLiftNumerics.
Module ArithmeticFusedOuterRootPriceCarriers.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation at0:=ArithmeticFusedOuterRootPriceChoice.value.
Local Abbreviation quote:=ArithmeticFusedOuterRootPriceChoice.quote.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation O H:=(ArithmeticTypedSingleSetup.new_source H).
Local Abbreviation z:=(fun _:nat=>Zero).
Definition bare w h:=ArithmeticWorkerConstructionLimits.instance (ArithmeticFusedOuterRootPriceChoice.compact w h)
 Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero.
Definition tables0:=ArithmeticFusedFutureBinderChoice.Tables Zero Zero z Zero Zero z Zero Zero.
Definition basis H n E e:=ArithmeticFusedOuterRootNames.basis H n E e Zero Zero z Zero Zero.
Lemma basis_tables H n E e R N q U I:ArithmeticFusedOuterRootNames.basis H n E e R N q U I=basis H n E e.
Proof.
 pose (obs:=ArithmeticFusedOuterRootNames.observer H e R N q U I).
 pose (empty:=ArithmeticFusedOuterRootNames.observer H e Zero Zero z Zero Zero).
 assert (hs:syntax_bound obs=syntax_bound empty) by reflexivity.
 assert (hn:normal_bound obs=normal_bound empty) by reflexivity.
 unfold basis,ArithmeticFusedOuterRootNames.basis,ArithmeticFusedFuturePhysicalRoot.basis,ArithmeticFusedFuturePhysicalChild.source_floor,
  ArithmeticFusedFutureObserverChoice.vis;fold obs empty;rewrite hs,hn;reflexivity.
Qed.
Definition wide H n E e:=ArithmeticFusedFutureLiftedBudget.width (basis H n E e) (ArithmeticFusedOuterRootNames.horizon H e).
Definition nominal S w h m B C D:=ArithmeticFusedFutureBinderChoice.high S (bare w h) C D w m B h tables0.
Definition capacity H n C D E e:=
 let h:=ArithmeticFusedOuterRootNames.horizon H e in let w:=wide H n E e in
 let m:=ArithmeticFusedFutureMapChoice.visible w h in
 nominal (O H) w h m (ArithmeticFusedFuturePhysicalAssembly.credit_limit m) C D.
Section Equal.
Context (O:parameters) (W T:ArithmeticWorkerConstructionSetup.parameters) (C D w m B h:term)
 (same:forall i,at0 W i=at0 T i).
Let sy:=same ArithmeticFusedOuterRootPriceChoice.Syntax. Let no:=same ArithmeticFusedOuterRootPriceChoice.Normal. Let wo:=same ArithmeticFusedOuterRootPriceChoice.Worker. Let en:=same ArithmeticFusedOuterRootPriceChoice.Entries.
Let sc:=same ArithmeticFusedOuterRootPriceChoice.Scopes. Let ds:=same ArithmeticFusedOuterRootPriceChoice.Destination. Let co:=same ArithmeticFusedOuterRootPriceChoice.Completion.
Definition base:ArithmeticFusedFutureBinderChoice.base O W=ArithmeticFusedFutureBinderChoice.base O T.
Proof. unfold ArithmeticFusedFutureBinderChoice.base,ArithmeticFusedReentryCarrier.base;
 cbn [ArithmeticFusedOuterRootPriceChoice.value] in sy,no,en,co;rewrite sy,no,en,co;reflexivity. Qed.
Definition logarithm:ArithmeticFusedFutureBinderChoice.logarithm W C D=ArithmeticFusedFutureBinderChoice.logarithm T C D.
Proof. unfold ArithmeticFusedFutureBinderChoice.logarithm;cbn [ArithmeticFusedOuterRootPriceChoice.value] in sc,wo;rewrite sc,wo;reflexivity. Qed.
Definition raw:ArithmeticFusedFutureBinderChoice.raw O W C D h=ArithmeticFusedFutureBinderChoice.raw O T C D h.
Proof. unfold ArithmeticFusedFutureBinderChoice.raw;rewrite base,logarithm;reflexivity. Qed.
Definition data:ArithmeticFusedFutureBinderChoice.data W C D h=ArithmeticFusedFutureBinderChoice.data T C D h.
Proof. unfold ArithmeticFusedFutureBinderChoice.data;rewrite logarithm;reflexivity. Qed.
Definition high:ArithmeticFusedFutureObserverChoice.hi W m B=ArithmeticFusedFutureObserverChoice.hi T m B.
Proof. unfold ArithmeticFusedFutureObserverChoice.hi;cbn [ArithmeticFusedOuterRootPriceChoice.value] in ds,co,sy,wo,no,en;rewrite ds,co,sy,wo,no,en;reflexivity. Qed.
Definition input:ArithmeticFusedFutureObserverChoice.input O W w m B=ArithmeticFusedFutureObserverChoice.input O T w m B.
Proof. unfold ArithmeticFusedFutureObserverChoice.input;rewrite high;reflexivity. Qed.
Definition reentry d:ArithmeticFusedFutureObserverChoice.reentry O W w m B h d=ArithmeticFusedFutureObserverChoice.reentry O T w m B h d.
Proof. unfold ArithmeticFusedFutureObserverChoice.reentry,ArithmeticFusedReentryCarrier.numerics;
 change (ArithmeticFusedReentryCarrier.base O W) with (ArithmeticFusedFutureBinderChoice.base O W);rewrite base,input;reflexivity. Qed.
Definition original d:ArithmeticFusedFutureObserverChoice.input_at O W w m B h d=ArithmeticFusedFutureObserverChoice.input_at O T w m B h d.
Proof. unfold ArithmeticFusedFutureObserverChoice.input_at;rewrite reentry,input;reflexivity. Qed.
Definition observer a b:
 let J:=ArithmeticFusedFutureBinderChoice.high O W C D w m B h a in
 let J0:=ArithmeticFusedFutureBinderChoice.high O T C D w m B h b in
 syntax_bound J=syntax_bound J0 /\ normal_bound J=normal_bound J0.
Proof.
 pose (d1:=ArithmeticFusedFutureBinderChoice.data W C D h);pose (d0:=ArithmeticFusedFutureBinderChoice.data T C D h).
 pose (c1:=ArithmeticFusedFutureObserverChoice.input_at O W w m B h d1);pose (c0:=ArithmeticFusedFutureObserverChoice.input_at O T w m B h d0).
 assert (eq:c1=c0) by (unfold c1,c0,d1,d0;rewrite data,original;reflexivity).
 pose (r1:=ArithmeticFusedFutureBinderChoice.raw O W C D h);pose (r0:=ArithmeticFusedFutureBinderChoice.raw O T C D h).
 pose (f1:=ArithmeticSupportedLiftNumerics.floor d1 h);pose (f0:=ArithmeticSupportedLiftNumerics.floor d0 h).
 change (ArithmeticTypingOffsetLimits.output c1 h r1 f1=ArithmeticTypingOffsetLimits.output c0 h r0 f0 /\
  ArithmeticTypingOffsetLimits.output_aux c1 h r1 f1=ArithmeticTypingOffsetLimits.output_aux c0 h r0 f0).
 unfold r1,r0,f1,f0,d1,d0;rewrite eq,raw,data;split;reflexivity.
Qed.
End Equal.
Definition root H n D A E e W maps a R N q U I
 (paid:ArithmeticFusedOuterRootPriceChoice.priced
  (ArithmeticFusedFutureLiftedBudget.width (ArithmeticFusedOuterRootNames.basis H n E e R N q U I)
   (ArithmeticFusedOuterRootNames.horizon H e)) (ArithmeticFusedOuterRootNames.horizon H e) W):
 let P:=ArithmeticFusedFutureFrameEntries.interpretation (ArithmeticFusedOuterRootNames.physical_root H n D A E e W maps a R N q U I) in
 let Q:=capacity H n (ArithmeticCheckerProgram.binary StructuralCodes.GExtend D A) D E e in
 syntax_bound P=syntax_bound Q /\ normal_bound P=normal_bound Q.
Proof.
 rewrite basis_tables in paid.
 unfold ArithmeticFusedOuterRootNames.physical_root,ArithmeticFusedFutureFrameEntries.interpretation,
  capacity,wide,nominal;cbn [ArithmeticFusedFutureFrameEntries.origin ArithmeticFusedFutureFrameEntries.worker
  ArithmeticFusedFutureFrameEntries.original_ctx ArithmeticFusedFutureFrameEntries.original_target ArithmeticFusedFutureFrameEntries.width
  ArithmeticFusedFutureFrameEntries.bound ArithmeticFusedFutureFrameEntries.price ArithmeticFusedFutureFrameEntries.duration ArithmeticFusedFutureFrameEntries.tables].
 rewrite basis_tables;apply observer;intro i;rewrite paid;destruct i;reflexivity.
Qed.
End ArithmeticFusedOuterRootPriceCarriers.
Print Assumptions ArithmeticFusedOuterRootPriceCarriers.root.
