(** Pay the actual high model at the physical root, including the source
    observer and all witness selections, from the unmodified input bounds. *)
From Stdlib Require Import Arith.PeanoNat.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedSingleSetup
 ArithmeticFusedOuterRootPriceArithmetic ArithmeticFusedOuterRootPriceStart ArithmeticFusedOuterRootPriceControls
 ArithmeticFusedOuterRootPriceInput ArithmeticFusedOuterRootPriceCarriers ArithmeticFusedOuterRootPriceChoice ArithmeticFusedOuterRootPriceOffset
 ArithmeticFusedOuterRootNames ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureMapChoice
 ArithmeticFusedFuturePhysicalAssembly ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticSupportedLiftNumerics
 ArithmeticFusedFutureCompactChoice ArithmeticFusedReentryCarrier ArithmeticTypedModelSyntax ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedOuterRootPriceAdmission.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Opaque iterate height.
Local Abbreviation model:=ArithmeticFusedOuterRootPriceStart.model.
Definition under G X t i j (order:Nat.leb i j=true) (p:derives G (Le t (iterate i X))):derives G (Le t (iterate j X)):=
 transitive G _ _ _ p (height_monotone i j (proj1 (Nat.leb_le i j) order) G X).
Definition enlarge G X P j (p:model G X P):model G (iterate j X) P.
Proof.
 ltac1:(destruct p as [bs bn bw be];constructor;eapply (under G X _ 0 j eq_refl);assumption).
Defined.
Definition compact_model G Y k (bk:derives G (Le k Y)):
 model G (iterate 100 Y) (ArithmeticTypedModelSyntax.instance k Zero Zero Zero Zero).
Proof.
 constructor.
 all: Control.enter (fun () => lazy_match! goal with [|-derives _ (Le ?x _)] =>
  ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(Y) x constr:(100)
  [(constr:(k),constr:(0),constr:(bk))] end).
Defined.
Section Root.
Context (G:list formula)(X:term)(H:ArithmeticTypedSingleSetup.parameters) (n D A E e:term).
Let O:=ArithmeticTypedSingleSetup.new_source H.
Let T:=ArithmeticTypedSingleSetup.target H.
Context (mo:model G X O)(mt:model G X T)(bn:derives G (Le n X))(bD:derives G (Le D X))(bA:derives G (Le A X))
 (bE:derives G (Le E X))(be:derives G (Le e X)).
Let h:=ArithmeticFusedOuterRootNames.horizon H e.
Let w:=ArithmeticFusedOuterRootPriceCarriers.wide H n E e.
Let m:=ArithmeticFusedFutureMapChoice.visible w h.
Let c:=ArithmeticFusedFuturePhysicalAssembly.credit_limit m.
Let k:=ArithmeticFusedFutureCompactChoice.budget w h.
Let W:=ArithmeticFusedOuterRootPriceControls.worker k.
Let C:=binary GExtend D A.
Let d:=ArithmeticFusedFutureBinderChoice.data W C D h.
Let Y:=iterate 2000 X.
Let Z:=iterate 4000 X.
Definition paid_context:derives G (Le C Y).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(C) constr:(2000)
 [(constr:(D),constr:(0),constr:(bD));(constr:(A),constr:(0),constr:(bA))]. Defined.
Definition paid_h:derives G (Le h Y).
Proof. ltac1:(apply (under G X _ 100 2000 eq_refl);apply ArithmeticFusedOuterRootPriceStart.horizon;assumption). Defined.
Definition paid_w:derives G (Le w Y).
Proof. ltac1:(apply (under G X _ 1250 2000 eq_refl);apply ArithmeticFusedOuterRootPriceStart.wide;assumption). Defined.
Definition paid_m:derives G (Le m Y).
Proof. ltac1:(apply (under G X _ 1450 2000 eq_refl);apply ArithmeticFusedOuterRootPriceStart.visible;assumption). Defined.
Definition paid_c:derives G (Le c Y).
Proof. ltac1:(apply (under G X _ 1600 2000 eq_refl);apply ArithmeticFusedOuterRootPriceStart.credit;assumption). Defined.
Definition paid_k:derives G (Le k Y).
Proof. ltac1:(apply (under G X _ 1850 2000 eq_refl);apply ArithmeticFusedOuterRootPriceStart.compact;assumption). Defined.
Let modelY:=enlarge G X O 2000 mo.
Let D0:=under G X D 0 2000 eq_refl bD.
Definition twice t i (inc:Nat.leb i 2000=true)(p:derives G (Le t (iterate i Y))):derives G (Le t Z).
Proof. ltac1:(unfold Z;change (iterate 4000 X) with (iterate (2000+2000) X);rewrite iterate_add;exact (under G Y t i 2000 inc p)). Defined.
Definition input:derives G (Le (ArithmeticFusedFutureObserverChoice.input_at O W w m c h d) (iterate 7610 X)).
Proof.
 ltac1:(change (iterate 7610 X) with (iterate (3610+4000) X);rewrite iterate_add;
 apply (ArithmeticFusedOuterRootPriceInput.pay G Z O W w m c h d);
 [apply (twice _ 750 eq_refl);exact (ArithmeticFusedOuterRootPriceControls.input G Y O k w m c modelY paid_k paid_w paid_m paid_c)|
  apply (twice _ 600 eq_refl);exact (ArithmeticFusedOuterRootPriceControls.base G Y O k modelY paid_k)|
  exact (twice _ 0 eq_refl paid_h)|exact (twice _ 0 eq_refl paid_w)|
  apply (twice _ 500 eq_refl);exact (ArithmeticFusedOuterRootPriceControls.data G Y k h C D paid_k paid_h paid_context D0)]).
Defined.
Definition raw:derives G (Le (ArithmeticFusedFutureBinderChoice.raw O W C D h) Z).
Proof. ltac1:(apply (twice _ 1200 eq_refl);exact (ArithmeticFusedOuterRootPriceControls.raw G Y O k h C D modelY paid_k paid_h paid_context D0)). Defined.
Definition floor:derives G (Le (ArithmeticSupportedLiftNumerics.floor d h) Z).
Proof. ltac1:(apply (twice _ 800 eq_refl);exact (ArithmeticFusedOuterRootPriceControls.floor G Y k h C D paid_k paid_h paid_context D0)). Defined.
Definition low W0 R N q U I (paid:ArithmeticFusedOuterRootPriceChoice.priced (ArithmeticFusedFutureLiftedBudget.width
 (ArithmeticFusedOuterRootNames.basis H n E e R N q U I) h) h W0):
 model G (iterate 2100 X) (ArithmeticWorkerConstructionSetup.source W0).
Proof.
 ltac1:(rewrite ArithmeticFusedOuterRootPriceCarriers.basis_tables in paid;
 destruct (compact_model G Y k paid_k) as [bs bo bw be0];
 change (iterate 2100 X) with (iterate (100+2000) X);rewrite iterate_add;constructor).
 all: Control.enter (fun () => lazy_match! goal with
 | [|-derives _ (Le (syntax_bound _) _)] =>ltac1:(change (derives G (Le (ArithmeticFusedOuterRootPriceChoice.value W0 ArithmeticFusedOuterRootPriceChoice.Syntax) (iterate 100 Y)));rewrite (paid ArithmeticFusedOuterRootPriceChoice.Syntax);exact bs)
 | [|-derives _ (Le (normal_bound _) _)] =>ltac1:(change (derives G (Le (ArithmeticFusedOuterRootPriceChoice.value W0 ArithmeticFusedOuterRootPriceChoice.Normal) (iterate 100 Y)));rewrite (paid ArithmeticFusedOuterRootPriceChoice.Normal);exact bo)
 | [|-derives _ (Le (worker_bound _) _)] =>ltac1:(change (derives G (Le (ArithmeticFusedOuterRootPriceChoice.value W0 ArithmeticFusedOuterRootPriceChoice.Worker) (iterate 100 Y)));rewrite (paid ArithmeticFusedOuterRootPriceChoice.Worker);exact bw)
 | [|-derives _ (Le (entry_bound _) _)] =>ltac1:(change (derives G (Le (ArithmeticFusedOuterRootPriceChoice.value W0 ArithmeticFusedOuterRootPriceChoice.Entries) (iterate 100 Y)));rewrite (paid ArithmeticFusedOuterRootPriceChoice.Entries);exact be0)
 end).
Defined.
Definition pay W0 maps a R N q U I
 (paid:ArithmeticFusedOuterRootPriceChoice.priced (ArithmeticFusedFutureLiftedBudget.width
 (ArithmeticFusedOuterRootNames.basis H n E e R N q U I) h) h W0):
 let P:=ArithmeticFusedFutureFrameEntries.interpretation (ArithmeticFusedOuterRootNames.physical_root H n D A E e W0 maps a R N q U I) in
 derives G (And (Le (syntax_bound P) (iterate 9000 X)) (Le (normal_bound P) (iterate 9000 X))).
Proof.
 ltac1:(destruct (ArithmeticFusedOuterRootPriceCarriers.root H n D A E e W0 maps a R N q U I paid) as [eqs eqn];
 cbv zeta in eqs,eqn |- *;rewrite eqs,eqn;
 change (iterate 9000 X) with (iterate (729+8271) X);rewrite iterate_add;
 apply (ArithmeticFusedOuterRootPriceOffset.pay G (ArithmeticFusedFutureObserverChoice.input_at O W w m c h d)
 h (ArithmeticFusedFutureBinderChoice.raw O W C D h) (ArithmeticSupportedLiftNumerics.floor d h) (iterate 8271 X));
 [exact (under G X _ 7610 8271 eq_refl input)|exact (under G X _ 2000 8271 eq_refl paid_h)|
 exact (under G X _ 4000 8271 eq_refl raw)|exact (under G X _ 4000 8271 eq_refl floor)]).
Defined.
End Root.
End ArithmeticFusedOuterRootPriceAdmission.
Print Assumptions ArithmeticFusedOuterRootPriceAdmission.pay.
