(** The source observer and the compact worker selected at the root have
    fixed charges relative to the singleton source and destination models. *)
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticFusedOuterRootPriceArithmetic
 ArithmeticFusedOuterRootPriceOffset ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureSourceObserver
 ArithmeticFusedFutureCommonObserver ArithmeticSupportedLiftNumerics ArithmeticFusedMemoryHorizon
 ArithmeticFusedFuturePhysicalRoot ArithmeticFusedFutureLiftedBudget ArithmeticFusedFutureMapChoice
 ArithmeticFusedFutureCompactChoice ArithmeticFusedFuturePhysicalAssembly.
Module ArithmeticFusedOuterRootPriceStart.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Record model G X P:=Model {
 syntax0:derives G (Le (syntax_bound P) X); normal0:derives G (Le (normal_bound P) X);
 worker0:derives G (Le (worker_bound P) X); entries0:derives G (Le (entry_bound P) X) }.
Arguments syntax0 {G X P} _. Arguments normal0 {G X P} _. Arguments worker0 {G X P} _. Arguments entries0 {G X P} _.
Ltac2 fields o p:=[(constr:(syntax_bound $o),constr:(0),constr:(syntax0 $p));(constr:(normal_bound $o),constr:(0),constr:(normal0 $p));
 (constr:(worker_bound $o),constr:(0),constr:(worker0 $p));(constr:(entry_bound $o),constr:(0),constr:(entries0 $p))].
Local Opaque iterate height.
Section Root.
Context (G:list formula) (X:term) (O T:parameters) (n E e:term) (mo:model G X O) (mt:model G X T)
 (bn:derives G (Le n X)) (be:derives G (Le E X)) (bt:derives G (Le e X)).
Let h:=ArithmeticFusedMemoryHorizon.horizon O T e.
Let C:=ArithmeticFusedFutureBinderChoice.source O.
Let data:=ArithmeticFusedFutureSourceObserver.data C.
Let F:=ArithmeticSupportedLiftNumerics.floor data h.
Let S0:=ArithmeticFusedFutureCommonObserver.observer (ArithmeticFusedFutureSourceObserver.prefix C h Zero Zero (fun _=>Zero)) Zero Zero Zero.
Let w:=ArithmeticFusedFuturePhysicalRoot.basis O T T S0 (Succ n) n E.
Let width:=ArithmeticFusedFutureLiftedBudget.width w h.
Let m:=ArithmeticFusedFutureMapChoice.visible width h.
Ltac2 inputs o mo t mt n bn e be z bt:=List.append (fields o mo) (List.append (fields t mt)
 [(n,constr:(0),bn);(e,constr:(0),be);(z,constr:(0),bt)]).
Definition horizon:derives G (Le h (iterate 100 X)).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(h) constr:(100) (inputs constr:(O) constr:(mo) constr:(T) constr:(mt) constr:(n) constr:(bn) constr:(E) constr:(be) constr:(e) constr:(bt)). Defined.
Definition source:derives G (Le C (iterate 100 X)).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(C) constr:(100) (inputs constr:(O) constr:(mo) constr:(T) constr:(mt) constr:(n) constr:(bn) constr:(E) constr:(be) constr:(e) constr:(bt)). Defined.
Definition source_floor:derives G (Le F (iterate 300 X)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(F) constr:(300)
 [(constr:(ArithmeticFusedFutureBinderChoice.source O),constr:(100),constr:(source));
 (constr:(ArithmeticFusedMemoryHorizon.horizon O T e),constr:(100),constr:(horizon));
 (constr:(C),constr:(100),constr:(source));(constr:(h),constr:(100),constr:(horizon))].
Defined.
Definition observer:derives G (And (Le (syntax_bound S0) (iterate 1029 X)) (Le (normal_bound S0) (iterate 1029 X))).
Proof.
 ltac1:(change (iterate 1029 X) with (iterate (729+300) X);rewrite iterate_add;
 apply (ArithmeticFusedOuterRootPriceOffset.pay G C h Zero F (iterate 300 X));
 [eapply transitive;[exact source|apply height_monotone;exact (proj1 (PeanoNat.Nat.leb_le 100 300) eq_refl)]|
  eapply transitive;[exact horizon|apply height_monotone;exact (proj1 (PeanoNat.Nat.leb_le 100 300) eq_refl)]|apply zero|exact source_floor]).
Defined.
Definition basis:derives G (Le w (iterate 1200 X)).
Proof.
 ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(w) constr:(1200)
 (List.append [(constr:(syntax_bound S0),constr:(1029),constr:(and_left _ _ _ observer));
 (constr:(normal_bound S0),constr:(1029),constr:(and_right _ _ _ observer))] (inputs constr:(O) constr:(mo) constr:(T) constr:(mt) constr:(n) constr:(bn) constr:(E) constr:(be) constr:(e) constr:(bt))).
Defined.
Definition wide:derives G (Le width (iterate 1250 X)).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(width) constr:(1250)
 [(constr:(w),constr:(1200),constr:(basis));(constr:(h),constr:(100),constr:(horizon))]. Defined.
Definition visible:derives G (Le m (iterate 1450 X)).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(m) constr:(1450)
 [(constr:(width),constr:(1250),constr:(wide));(constr:(h),constr:(100),constr:(horizon))]. Defined.
Definition credit:derives G (Le (ArithmeticFusedFuturePhysicalAssembly.credit_limit m) (iterate 1600 X)).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(ArithmeticFusedFuturePhysicalAssembly.credit_limit m) constr:(1600)
 [(constr:(m),constr:(1450),constr:(visible))]. Defined.
Definition compact:derives G (Le (ArithmeticFusedFutureCompactChoice.budget width h) (iterate 1850 X)).
Proof. ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(X) constr:(ArithmeticFusedFutureCompactChoice.budget width h) constr:(1850)
 [(constr:(width),constr:(1250),constr:(wide));(constr:(h),constr:(100),constr:(horizon))]. Defined.
End Root.
End ArithmeticFusedOuterRootPriceStart.
Print Assumptions ArithmeticFusedOuterRootPriceStart.compact.
