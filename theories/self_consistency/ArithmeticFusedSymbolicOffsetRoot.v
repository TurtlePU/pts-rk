(** One offset allocation supplies both the destination of every weakening
    and the normalized checker used by the captured-site induction. The
    chosen checker's original and normalized tables are literally the
    offset destination's tables for every descendant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTermTowerBounds
 ArithmeticCapturedLowerEntry ArithmeticSourceBinderOffsets ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticProjectedSortedLookup ArithmeticSortedLookupMap
 ArithmeticTypingOffsetParameters ArithmeticOffsetOutputObserver ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSourceTypedEndpoint ArithmeticTypedSourceTransfer
 ArithmeticParallelPassObservation ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicTargetWindow.
Module ArithmeticFusedSymbolicOffsetRoot.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation limit:=ArithmeticSourceBinderOffsets.limits. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation xt:=(binary GExtend).
Definition target F T A:=HereditaryNormalParameters (O.out_bound F)(O.out_aux_bound F) Zero (ArithmeticTypedModelSyntax.entry_limit Zero)(O.out_original F)(O.out_aux F)T A.
Definition map0 Q F:=ArithmeticSortedLookupMap.mapped (syntax_bound Q)(syntax_table Q)(O.out_bound F)(O.out_original F).
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition caps G Q Z F T A v (room:derives G (limit Q Z v))(allocation:derives G (alloc F v))(model:derives G (conditions(target F T A))):
 derives G (And (inc Q (target F T A))(price Q (target F T A))).
Proof.
 pose (fund:=ArithmeticOffsetOutputObserver.space _ _ _ allocation).
 assert (n:derives G (Le (normal_bound Q) v)) by field room.
 assert (s:derives G (Le (syntax_bound Q) v)) by field room.
 assert (h:derives G (Le (it 256 (ArithmeticFusedSymbolicTargetWindow.radius(normal_bound Q)))(it 942 v))).
 { unfold ArithmeticFusedSymbolicTargetWindow.radius;rewrite <-ArithmeticTermTowerBounds.iterate_add.
   eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact n|apply ArithmeticTermTowerBounds.height_monotone;lia]. }
 apply and_intro;[apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;field room|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact model|apply and_intro]]|apply and_intro].
 - eapply transitive;[exact s|eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 942)|exact (and_left _ _ _ fund)]].
 - eapply transitive;[exact n|eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 942)|exact (and_right _ _ _ fund)]].
 - exact (transitive _ _ _ _ h (and_left _ _ _ fund)).
 - exact (transitive _ _ _ _ h (and_right _ _ _ fund)).
Qed.
Definition raised G P Z n D u V g (I:derives G (inc P Z))(r:derives G (typed P n D u V g)):derives G (typed Z n D u V g).
Proof. apply and_intro;[eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I);field r|apply and_intro].
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I);field r.
 - apply and_intro;[eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I);field r|
 eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I);field r].
Qed.
Definition prepared G Q Z v (s:nat->term)F T A:=prod
 (derives G (ArithmeticSourceBinderOffsets.started F Q Z v (s 0)(s 1)(s 2)(s 3)(s 7)(s 8)))
 ((derives G (conditions(target F T A)))*(derives G (And (inc Q (target F T A))(price Q (target F T A))))*
  (derives G (map0 Q F (xt(s 1)(s 3))(s 1)Zero(s 3))))%type.
Definition supply G Q Z v s t x h y j X (room:derives G (limit Q Z v))(call:derives G (row Q s t x h y j))
 (use:forall J f F T A,mv G J f->prepared J (rename_parameters f Q)(rename_parameters f Z)(rn f v)(ren f s) F T A->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticProjectedBinderBudget.construct G v);intros J f F m allocation.
 eapply (ArithmeticOffsetOutputObserver.observe J F (rn f v));[exact allocation|];intros K g T A move ready.
 set (fg:=fun i=>g(f i));pose (go:=ArithmeticSourceStageSelection.compose G J K f g m move).
 pose (P:=rename_parameters fg Q);pose (W:=rename_parameters fg Z);pose (F0:=O.rename_parameters g F);pose (r:=ren fg s).
 pose proof (go _ room) as paid;rewrite ArithmeticSourceBinderOffsets.limits_ren in paid.
 pose proof (go _ call) as rr;rewrite ArithmeticCapturedLowerEntry.row_ren in rr.
 pose proof (move _ allocation) as chosen;rewrite ArithmeticProjectedBinderBudget.allocation_ren,ArithmeticEquality.rename_term_comp in chosen.
 assert (start:derives K (ArithmeticSourceBinderOffsets.input P (r 0)(r 1)(r 2)(r 3)(r 7)(r 8))).
 { apply and_intro;[field rr|apply and_intro;field rr]. }
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use K fg F0 T A go);split.
 - eapply ArithmeticSourceBinderOffsets.initialize;[exact chosen|exact paid|exact start].
 - split;[split;[exact ready|eapply (caps K P W F0 T A);[exact paid|exact chosen|exact ready]]|].
   apply (ArithmeticProjectedSortedLookup.initial K F0 (rn fg v));[exact chosen|field paid|field paid].
Qed.
End ArithmeticFusedSymbolicOffsetRoot.
Print Assumptions ArithmeticFusedSymbolicOffsetRoot.supply.
