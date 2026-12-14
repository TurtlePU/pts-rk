(** Prepare the next comparison solely from its retained source fields,
    the earlier completed application, and the genuine computed sibling.
    The new worker outcomes are never supplied. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticStructuralCallBounds ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations ArithmeticTypedDestinationCarriers ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticIdentityReplaceSetup ArithmeticSupportedLiftResult ArithmeticNormalizedProgram
 ArithmeticFusedSpineOrigin ArithmeticFusedSpineReplay ArithmeticFusedSpineHead ArithmeticFusedSpineImages ArithmeticFusedSpineExtension ArithmeticFusedSpineTelescope ArithmeticFusedSpineComparison ArithmeticFusedSpineTrace ArithmeticFusedSpineTyping ArithmeticFusedMixedTelescope
 ArithmeticFusedFutureZeroImage ArithmeticFusedFlatPair ArithmeticFusedFlatFuture ArithmeticFusedFlatTrace ArithmeticFusedFlatPreparation ArithmeticFusedZeroVisibleBudget ArithmeticFusedRankOneEnvironmentReplay ArithmeticUniformRawReplacement
 ArithmeticJointEnvironment ArithmeticPairSquaring ArithmeticEnvironmentShiftPolynomial ArithmeticFusedZeroSelection.
Module ArithmeticFusedFlatRequest.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation K:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation square:=ArithmeticPairSquaring.square.
Local Abbreviation raw:=ArithmeticUniformRawReplacement.size.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation look:=ArithmeticFusedSpineTelescope.scope.
Local Abbreviation shifted:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation rf:=ArithmeticFusedFlatFuture.fields.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition maximum m z E:=sum [m;square E;raw z].
Definition charge I P O S N m z k n E u t T:=let d:=maximum m z E in
 And (ArithmeticFusedSpineComparison.resources I P N (K P) d n u) (And (ArithmeticFusedSpineTrace.resources I P N O d)
 (And (ArithmeticFusedSpineTyping.observer S N) (And (ArithmeticFusedFlatPreparation.room N (ArithmeticFusedSpineTrace.data O d))
 (And (Le (ext (square E) fresh)(worker_bound (K P))) (And (Le (invoke Scope [Succ k;Add t T])(syntax_bound O))
 (Le (invoke Scope [Succ k;fresh])(syntax_bound N))))))).
Theorem prepare G I P O S N J R m z k C n D E F A u X t T v Z b c
 (C1:derives G (charge I P O S N m z k n E u t T))
 (Y:derives G (ArithmeticFusedMixedTelescope.inputs O P N J m k C n D E A u X))
 (OLD:derives G (ArithmeticFusedSpineReplay.history O (K P) R z n k C E t T (lam X v)(pi X Z)))
 (MR0:derives G (conditions R))
 (SH:derives G (shifted (K P) E F))
 (FT:derives G (ArithmeticFusedSpineOrigin.fields O (K P) k C n E F t T v X Z A b c)):
 derives G (ArithmeticFusedFlatPair.comparison I P O S N (K P) (rf k (ext C A) n D E F u (maximum m z E) b c v Z)).
Proof.
 pose (W:=K P). pose (d:=maximum m z E).
 pose proof (and_left _ _ _ C1) as cmp;pose proof (and_left _ _ _ (and_right _ _ _ C1)) as rc.
 assert (hp:derives G (ArithmeticFusedSpineHead.room N W d)) by (get cmp).
 assert (mk:derives G (conditions W)) by (get hp). assert (mn:derives G (conditions N)) by (get hp).
 assert (mo:derives G (conditions O)) by (get Y).
 assert (low:derives G (ArithmeticFusedSpineExtension.support P N m)) by (get Y).
 assert (env:derives G (ArithmeticJointEnvironment.environment O W J m Zero k C n D E)) by (get Y).
 assert (bs:derives G (ArithmeticFusedZeroVisibleBudget.fields z n k E t T)) by (get OLD).
 assert (vis:derives G (ArithmeticFusedZeroVisibleBudget.observed O W R z n k C E t T (lam X v)(pi X Z))).
 { unfold ArithmeticFusedZeroVisibleBudget.observed;do 7 (apply and_intro;[first [assumption|get OLD|get env]|]);exact bs. }
 pose proof (ArithmeticFusedZeroVisibleBudget.both _ _ _ _ _ _ _ _ _ _ _ _ _ vis) as prices.
 assert (bm:derives G (Le m d)) by (unfold d,maximum;ArithmeticFusedZeroSelection.pick).
 assert (rn:derives G (Le (raw z) d)) by (unfold d,maximum;ArithmeticFusedZeroSelection.pick).
 assert (bn:derives G (Le n d)) by (eapply transitive;[get Y|exact bm]).
 assert (bk:derives G (Le (Succ k) d)) by (eapply transitive;[get Y|exact bm]).
 assert (be:derives G (Le (ext E u) d)) by (eapply transitive;[get Y|exact bm]).
 assert (bu:derives G (Le u d)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact be]).
 assert (bv:derives G (Le v d)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply transitive;[get prices|exact rn]]).
 assert (bz:derives G (Le Z d)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply transitive;[get prices|exact rn]]).
 assert (bf:derives G (Le F (square E))) by (eapply ArithmeticEnvironmentShiftPolynomial.bound;[exact (original_model _ _ mk)|exact (worker_model _ _ mk)|exact SH]).
 assert (bd:derives G (Le F d)) by (eapply transitive;[exact bf|unfold d,maximum;ArithmeticFusedZeroSelection.pick]).
 assert (nworker:derives G (Le n (worker_bound W))).
 { eapply transitive;[get Y|];eapply transitive with (t:=ArithmeticFusedMixedTelescope.get_limit m);
 [exact (ArithmeticCallBounds.call_field G (slot EnvGet)[m;m;m] 0)|get Y]. }
 assert (lift:derives G (ArithmeticHereditaryNormalSyntax.environment W (Succ n)(ext F fresh))).
 { eapply ArithmeticHereditaryNormalOperations.lifted_normal;[exact mk|exact nworker| |get env|exact SH];eapply transitive with (t:=ext (square E) fresh);
 [unfold binary,unary;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]|get C1]. }
 pose proof (ArithmeticFusedMixedTelescope.append _ O P N J m k C n D E A u X Y) as ext0.
 pose proof (and_left _ _ _ ext0) as extenv.
 pose proof (ArithmeticTypedDestinationCarriers.normal_environment G W N n (ext E u) mk mn ltac:(get hp) ltac:(get low) ltac:(get low) ltac:(get extenv)) as nn.
 pose proof (ArithmeticTypedDestinationCarriers.worker G W N EnvScope [n;Succ k;ext E u] mk mn ltac:(get hp) ltac:(get hp) ltac:(get extenv)) as sn.
 pose proof (ArithmeticTypedDestinationCarriers.worker G W N EnvShift [E;F] mk mn ltac:(get hp) ltac:(get hp) SH) as sm.
 pose proof (ArithmeticModelCarrier.original_fact G (syntax_bound W)(syntax_bound N)(syntax_table W)(syntax_table N) Scope [n;u] ltac:(get hp) (original_model _ _ mk)(original_model _ _ mn) ltac:(get Y)) as su.
 assert (bi:derives G (Le (Succ k)(ArithmeticIdentityReplaceSetup.normal_bound I))).
 { eapply transitive with (t:=normal_bound O);[|get rc]. exact (ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G (normal_table O)(Succ(normal_bound O))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal)[Succ k;b] 0 ltac:(get FT))). }
 assert (bsrc:derives G (Le b (Add t T))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;get FT|apply ArithmeticAdditionCancellation.extend_right]).
 assert (csrc:derives G (Le c (Add t T))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;get FT|apply ArithmeticDigitBounds.extend_left]).
 assert (side:forall h y,derives G (nf O (Succ k) h)->derives G (Le h (Add t T))->derives G (replaced W Zero (Succ n)(ext F fresh) h y)->derives G (Le y d)->derives G (ArithmeticFusedFlatTrace.input P O N d k n F u h y)).
 { intros h y h0 h1 h2 h3;unfold ArithmeticFusedFlatTrace.input;apply and_intro;[exact h0|apply and_intro].
   - eapply transitive with (t:=invoke Scope [Succ k;Add t T]);[unfold invoke;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]|get C1].
   - do 6 (apply and_intro;[first [assumption|get C1]|]);apply and_intro;assumption. }
 unfold ArithmeticFusedFlatPair.comparison;cbn [rf ArithmeticFusedFlatFuture.fields].
 apply and_intro;[exact cmp|apply and_intro].
 - unfold ArithmeticFusedSpineComparison.input;apply and_intro;[unfold ArithmeticFusedRankOneEnvironmentReplay.inputs;do 3 (apply and_intro;[assumption|]);exact be|].
   do 3 (apply and_intro;[first [assumption|get Y]|]);exact bi.
 - apply and_intro;[exact rc|apply and_intro;[eapply side;first [assumption|get FT]|apply and_intro;[eapply side;first [assumption|get FT]|]]].
   apply and_intro;[get C1|apply and_intro;[exact nn|get C1]].
Qed.
End ArithmeticFusedFlatRequest.
Print Assumptions ArithmeticFusedFlatRequest.prepare.
