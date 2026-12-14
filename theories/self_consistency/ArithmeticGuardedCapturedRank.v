(** The actual product classifier of a captured callee bounds the next
    argument grade. A rank-one callee therefore discharges both residual
    substitutions in the original checker for every typed new operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram
 ArithmeticTypedSourceTransfer ArithmeticTypedRankDescent ArithmeticTypedProductGrades ArithmeticGuardedCapturedArgument ArithmeticGuardedArgumentSelection ArithmeticCapturedLowerEntry
 ArithmeticSourceTypedEndpoint ArithmeticTermTowerBounds ArithmeticCapturedIntermediate ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom
 ArithmeticGuardedSourceReserve ArithmeticGuardedSourceArgument ArithmeticBinaryConstructors.
Module ArithmeticGuardedCapturedRank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation cls:=ArithmeticTypedEnvironmentSyntax.classified.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation goal:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation dst:=ArithmeticGuardedArgumentSelection.funded.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Definition bounds G P Q s b x h y j r (M:derives G (conditions Q))(I:derives G (inc P Q))
 (R:derives G (row P s b x h y j))(C:derives G (cls Q r (s 0)(s 1)(pi (s 3)(s 4)))):
 derives G (ArithmeticTypedProductGrades.bounds (s 8)(s 10) r).
Proof.
 eapply (ArithmeticTypedRankDescent.classified_bounds G Q r (s 0)(s 1)(s 3)(s 4)(s 7)(s 8)(s 9)(s 10));[exact M| | | | | |exact C].
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I);near R.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I);near R.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I);near R.
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get R.
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get R.
Qed.
Definition at_one G P Q N s b x h y j v (M:derives G (conditions P))(MQ:derives G (conditions Q))(MN:derives G (conditions N))
 (I:derives G (inc P Q))(J:derives G (inc P N))(S0:derives G (Le (syntax_bound P)(it 3669 v)))(N0:derives G (Le (normal_bound P)(it 3669 v)))
 (F:derives G (dst N (it (4781+3669) v)))(R:derives G (row P s b x h y j))(C:derives G (cls Q (Succ Zero)(s 0)(s 1)(pi(s 3)(s 4)))):
 derives G (goal N (s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 pose proof (bounds _ _ _ _ _ _ _ _ _ _ MQ I R C) as pair.
 eapply (ArithmeticGuardedCapturedArgument.at_funded G P N s b x h y j v M MN J S0 N0 F);[|exact R].
 apply imp_intro,under,ArithmeticDiscreteOrder.reflects;exact (and_left _ _ _ pair).
Qed.
Theorem returned G e a b c r d i k w p wa wc wt wx v q j h u z P Q s body x dx y dy
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(place:ArithmeticCapturedIntermediate.room G (at_model w) P (at_model b) v)
 (MQ:derives G (conditions Q))(I:derives G (inc P Q))(R:derives G (row P s body x dx y dy))
 (C:derives G (cls Q (Succ Zero)(s 0)(s 1)(pi(s 3)(s 4)))):derives G (goal (at_model b)(s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 destruct place as [M fromC into sx nx bs bn ws st].
 destruct (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [mp dest incl sx0 nx0 ds dn nd dc].
 pose proof (ArithmeticGuardedSourceReserve.beta_seed (4781+3669) ltac:(apply PeanoNat.Nat.leb_le;vm_compute;reflexivity) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as charge.
 exact (at_one _ _ _ _ _ _ _ _ _ _ _ M MQ dest I into bs bn (ArithmeticGuardedSourceArgument.funded _ _ _ _ charge) R C).
Qed.
End ArithmeticGuardedCapturedRank.
Print Assumptions ArithmeticGuardedCapturedRank.returned.
