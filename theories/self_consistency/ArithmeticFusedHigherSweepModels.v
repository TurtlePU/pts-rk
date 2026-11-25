(** Frames for an internally bounded comparison. The only extra capacities
    cover the scope and normal queries at the actual shifted argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticNormalEnvironmentBounds ArithmeticScopeCarrier ArithmeticCallBounds ArithmeticNormalizedProgram ArithmeticNormalCallBounds ArithmeticNormalShift
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedHigherSweepSyntax
 ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionArgumentAction ArithmeticSuperdevelopmentSubstitutionArgument
 ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticParallelPassObservation ArithmeticFusedZeroFrameWitnesses
 ArithmeticGuardedSweepAbsorption ArithmeticFusedOuterPassLeaves ArithmeticParallelPassFunctionality ArithmeticParallelPassNodeAgreement ArithmeticSuperdevelopmentSubstitutionIdentityAtoms ArithmeticNormalConstructors ArithmeticArgumentPruning ArithmeticAdditionCancellation.
Module ArithmeticFusedHigherSweepModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedHigherSweepSyntax.ArithmeticFusedHigherSweepSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ps:=ArithmeticSuperdevelopmentSubstitutionActionModels.settings. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation scope:=ArithmeticScopeCarrier.scope_limit. Local Abbreviation both:=ArithmeticNormalCallBounds.both_head.
Record settings G (p:nat->term):Type:=Setup {
 graph:ps G p; first:derives G (fr (left p));second:derives G (fr (right p));fixed:derives G (conditions (normal p));
 scope_room:derives G (Le (scope (Succ(p 6)))(syntax_bound (normal p)));
 normal_room:derives G (Le (both (Succ(p 6))(Succ(p 6)))(normal_bound (normal p))) }.
Arguments graph {G p} _. Arguments first {G p} _. Arguments second {G p} _. Arguments fixed {G p} _.
Definition lift G p K f (move:mv G K f) q (e:forall i,q i=rn f (p i)) (S:settings G p):settings K q.
Proof.
 destruct S as [gg fm sm mm s n];constructor;[exact (ArithmeticSuperdevelopmentSubstitutionActionModels.lift G p K f move q e gg)| | | | |].
 - pose proof (move _ fm) as H;rewrite ArithmeticParallelPassObservation.frame_rename in H;unfold fr,ArithmeticParallelPassObservation.ren,left in *;repeat rewrite e;exact H.
 - pose proof (move _ sm) as H;rewrite ArithmeticParallelPassObservation.frame_rename in H;unfold fr,ArithmeticParallelPassObservation.ren,right in *;repeat rewrite e;exact H.
 - pose proof (move _ mm) as H;rewrite conditions_rename in H;unfold normal;repeat rewrite e;exact H.
 - pose proof (move _ s) as H;cbn [rename_formula] in H;rewrite ArithmeticScopeCarrier.scope_limit_rename in H;unfold normal;repeat rewrite e;exact H.
 - pose proof (move _ n) as H;cbn [rename_formula] in H;rewrite ArithmeticNormalCallBounds.both_rename in H;unfold normal;repeat rewrite e;exact H.
Defined.
Definition shifted G p n y b (F:settings G p)(N:derives G (Le n (p 6)))(Y:derives G (nf (normal p)n y))
 (L:derives G (ArithmeticSuperdevelopmentSubstitutionArgument.shifted p Zero y b)):derives G (nf (normal p)(Succ n)b).
Proof.
 pose (cm:=ArithmeticSuperdevelopmentSubstitutionActionModels.raw_model G p (graph F)).
 pose (bk:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G (p 7)(Succ(p 6)) Shift [Zero;y;b] 2 L)).
 pose (bk1:=ArithmeticOrderDeductions.successor_right _ _ _ bk);pose (nn:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ N).
 pose (s:=scope_room G p F);pose (h:=normal_room G p F).
 eapply (ArithmeticNormalShift.normal_shift G true (normal_bound (normal p))(syntax_bound (normal p))(syntax_table (normal p))(normal_table (normal p))n Zero y b).
 - exact (original_model _ _ (fixed F)).
 - exact (normal_model _ _ (fixed F)).
 - exact Y.
 - eapply ArithmeticModelCarrier.original_fact;[eapply ArithmeticCallBounds.forget_successor,ArithmeticScopeCarrier.carrier_bound;exact s|exact cm|exact (original_model _ _ (fixed F))|exact L].
 - exact (ArithmeticScopeCarrier.head_bound G _ _ _ _ s nn bk1).
 - eapply transitive;[|exact h];apply ArithmeticAdditionOrder.monotone;apply ArithmeticNormalEnvironmentBounds.call_two_mono;assumption.
Defined.
Definition leaves G p m t var (F:settings G p):
 derives G (row p m (unary (ArithmeticNormalConstructors.leaf_tag var)t) (unary (ArithmeticNormalConstructors.leaf_tag var)t)).
Proof.
 apply build;intros K f move n k x y a b z w data norm oa ob;rewrite !ArithmeticArgumentPruning.unary_rename in data.
 pose (q:=ren f p);fold q in data,norm,oa,ob.
 pose (ff:=lift G p K f move q (fun _=>eq_refl) F);pose (model:=graph ff).
 pose (rw:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))))).
 pose (left_raw:=and_left _ _ _ rw);pose (right_raw:=and_right _ _ _ rw).
 pose (pair:=ArithmeticSuperdevelopmentSubstitutionIdentityAtoms.leaves K var (q 6)(q 7) k x y (rn f t) a b (ArithmeticSuperdevelopmentSubstitutionActionModels.raw_model K q model) left_raw right_raw).
 eapply or_elim;[exact pair| |].
 - eapply ArithmeticParallelPassFunctionality.observed;[apply under;exact (first ff)|apply under;exact (second ff)|eapply ArithmeticParallelPassNodeAgreement.input;[apply here|apply under;exact oa]|apply under;exact ob].
 - pose (xp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))).
   pose (edge:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))))).
   pose (bounds:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
   assert (base:derives K (Le n (q 13))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact bounds]).
   pose (g0:=ArithmeticSuperdevelopmentSubstitutionActionModels.inject_argument K q n x y model base xp edge).
   eapply transitivity;[apply symmetry;eapply (ArithmeticGuardedSweepAbsorption.one _ (normal q)(left q)(q 10)(q 8)(q 9)(q 11) n x y z)|eapply (ArithmeticFusedOuterPassLeaves.fix_normal _ (normal q)(right q)n y w)].
   + apply under;exact (fixed ff).
   + apply under;exact (ArithmeticSuperdevelopmentSubstitutionActionModels.target_raw K q model).
   + apply under;exact (ArithmeticSuperdevelopmentSubstitutionActionModels.target_graph model).
   + apply under;exact (first ff).
   + exists (q 4),(q 5);split;apply under;[exact (ArithmeticSuperdevelopmentSubstitutionActionModels.scope_model K q model)|exact (and_left _ _ _ xp)].
   + apply under;exact g0.
   + eapply ArithmeticParallelPassNodeAgreement.input;[eapply and_left;apply here|apply under;exact oa].
   + apply under;exact norm.
   + apply under;exact (fixed ff).
   + apply under;exact (second ff).
   + apply under;exact norm.
   + eapply ArithmeticParallelPassNodeAgreement.input;[eapply and_right;apply here|apply under;exact ob].
Defined.
End ArithmeticFusedHigherSweepModels.
Print Assumptions ArithmeticFusedHigherSweepModels.leaves.
