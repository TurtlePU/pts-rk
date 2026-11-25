(** A uniform reserve for the counted computation at every reached source application. *)
From Stdlib Require Import Lists.List Lia.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticProjectedBinderHeight ArithmeticStandardRecoveryCapacity ArithmeticFixedStandardReadback
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticStandardOffsetSetup ArithmeticOffsetReadbackInput ArithmeticFusedGradedFunding
 ArithmeticFusedFramedFunding ArithmeticFusedReentryCarrier ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedNumerics
 ArithmeticFusedZeroApplicationClosure ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticFusedFutureObserverChoice
 ArithmeticSubstitutionModelRecovery ArithmeticScopeCarrier ArithmeticScopeModelRecovery ArithmeticFormulaActions ArithmeticFusedIndexedApplicationSquare ArithmeticFusedIndexedApplicationSubstitution.
Set Default Proof Mode "Classic".
Module ArithmeticFusedIndexedApplicationBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate. Local Abbreviation H:=ArithmeticTermTowerBounds.height.
Local Abbreviation price:=ArithmeticFusedFramedFunding.price0. Local Abbreviation raw:=ArithmeticSubstitutionModelRecovery.size.
Local Abbreviation scope:=ArithmeticFusedIndexedApplicationSubstitution.scope_size. Local Abbreviation width:=ArithmeticFusedIndexedApplicationSquare.width.
Local Abbreviation selected:=ArithmeticFusedReentryCarrier.target.
Local Abbreviation B:=ArithmeticFusedIndexedApplicationSquare.room.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation size:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation projection:=ArithmeticStandardOffsetSetup.src_bound.
Local Abbreviation paid:=ArithmeticTypingOffsetParameters.standards.
Local Opaque ArithmeticTermTowerBounds.height ArithmeticTermTowerBounds.iterate.
Lemma raw_height:H (raw (price (Var 0)))<=1706.
Proof. ltac2:(lazy_match! goal with [|-ArithmeticTermTowerBounds.height ?t <= _]=>let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.
Lemma scope_height:H (scope (price (Var 0)))<=1706.
Proof. ltac2:(lazy_match! goal with [|-ArithmeticTermTowerBounds.height ?t <= _]=>let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.
Lemma recovery_height:ArithmeticStandardRecoveryCapacity.fixed_height<=552.
Proof. unfold ArithmeticStandardRecoveryCapacity.fixed_height.
 ltac2:(lazy_match! goal with [|-ArithmeticTermTowerBounds.height ?t <= _]=>let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in rewrite $p;ltac1:(lia) end). Qed.
Lemma scope_sub w f:subst_term f (scope w)=scope (subst_term f w).
Proof. unfold scope;rewrite ArithmeticScopeModelRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst;cbn [subst_term];rewrite ArithmeticSubstitutionModelRecovery.size_subst;reflexivity. Qed.
Lemma room_ren q w c f:rename_formula f (B q w c)=B (qr f q) (rename_term f w) (rename_term f c).
Proof. unfold B,scope;cbn [rename_formula];rewrite ArithmeticScopeModelRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename,
 !ArithmeticTermTowerBounds.iterate_rename,!ArithmeticFusedIndexedApplicationSquare.width_ren,!ArithmeticSubstitutionModelRecovery.size_rename;
 cbn [rename_term];rewrite ArithmeticSubstitutionModelRecovery.size_rename;reflexivity. Qed.
Definition inputs G x:derives G (And (Le (price x) (selected x)) (And (Le (raw (price x)) (selected x)) (Le (scope (price x)) (selected x)))).
Proof.
 pose proof (ArithmeticFusedGradedFunding.lookup_reserve G x) as base.
 apply and_intro;[eapply transitive;[apply ArithmeticFusedFramedFunding.price_bound|eapply transitive with (t:=tower 1706 x);[apply ArithmeticTermTowerBounds.height_monotone;lia|exact base]]|apply and_intro].
 - pose proof (ArithmeticTermTowerBounds.expression_bound (raw (price (Var 0))) G (fun _=>x) x (fun _=>reflexive _ _)) as b.
   rewrite ArithmeticSubstitutionModelRecovery.size_subst,ArithmeticFusedFramedFunding.price_sub in b;eapply transitive;[exact b|eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,raw_height|exact base]].
 - pose proof (ArithmeticTermTowerBounds.expression_bound (scope (price (Var 0))) G (fun _=>x) x (fun _=>reflexive _ _)) as b.
   rewrite scope_sub,ArithmeticFusedFramedFunding.price_sub in b;eapply transitive;[exact b|eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone,scope_height|exact base]].
Defined.
Definition reserve x:=tower (552+6) (selected x).
Definition room G q x c (pq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (bc:derives G (Le c (selected x)))
 (have:derives G (Le (reserve x) (size q))):derives G (B q (price x) c).
Proof.
 pose proof (inputs G x) as i. pose proof (and_left _ _ _ i) as w.
 pose proof (and_left _ _ _ (and_right _ _ _ i)) as r. pose proof (and_right _ _ _ (and_right _ _ _ i)) as s.
 assert (all:derives G (Le (selected x) (size q))) by (eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact have]).
 assert (wide:derives G (Le (width (price x) c) (tower 6 (selected x)))).
 { pose (f:=fun k:nat=>match k with 0=>price x|1=>raw (price x)|_=>c end).
   assert (ok:forall k,derives G (Le (f k) (selected x))) by (intros [|[|k]];assumption).
   pose proof (ArithmeticTermTowerBounds.expression_bound (Add (Var 0) (Add (Var 1) (Var 2))) G f (selected x) ok) as b.
   eapply transitive;[exact b|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia]. }
 assert (std:derives G (Le (size q) (projection (paid q)))) by (apply ArithmeticOffsetReadbackInput.source_capacity,ArithmeticTypingOffsetSetup.readback_input_capacity,pq).
 apply and_intro;[eapply transitive;[exact r|exact all]|apply and_intro;[eapply transitive;[exact s|exact all]|apply and_intro]].
 - eapply transitive;[|eapply transitive;[exact have|exact std]].
   unfold reserve;rewrite ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact wide|apply ArithmeticTermTowerBounds.height_monotone,recovery_height].
 - eapply transitive;[|exact have]. unfold reserve;rewrite ArithmeticTermTowerBounds.iterate_add,ArithmeticProjectedBinderHeight.readback_cost;apply ArithmeticTermTowerBounds.monotone,wide.
Defined.
End ArithmeticFusedIndexedApplicationBudget.
Print Assumptions ArithmeticFusedIndexedApplicationBudget.room.
