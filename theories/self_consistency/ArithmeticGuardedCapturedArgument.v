(** Pay for the two real generated substitutions inside the target of the
    original beta rule, including when its projected body is an application. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup
 ArithmeticGuardedSourceArgument ArithmeticGuardedPriceTemplate ArithmeticGuardedArgumentSelection ArithmeticGuardedArgumentEndpoint ArithmeticGuardedArgumentWorker ArithmeticGuardedReadbackEndpoint
 ArithmeticGuardedSourceReserve ArithmeticTypedSourceTransfer ArithmeticCapturedLowerEntry ArithmeticCapturedIntermediate ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaLeafCases
 ArithmeticTypedEnvironmentSyntax ArithmeticSourceTypedEndpoint ArithmeticSourceLocations ArithmeticTypedModelSyntax ArithmeticTermTowerBounds.
Module ArithmeticGuardedCapturedArgument.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation dst:=ArithmeticGuardedArgumentSelection.funded.
Local Abbreviation size:=ArithmeticGuardedArgumentSelection.size.
Local Abbreviation grd U av:=(Imp (ArithmeticTypedEnvironmentSyntax.lambda U)(Le av Zero)).
Local Abbreviation goal:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition at_funded G P N s body x dx y dy v
 (M:derives G (conditions P))(MN:derives G (conditions N))(incl:derives G (ArithmeticTypedSourceTransfer.includes P N))
 (syn:derives G (Le (syntax_bound P)(it 3669 v)))(nor:derives G (Le (normal_bound P)(it 3669 v)))
 (pay:derives G (dst N (it (4781+3669) v)))(Guard:derives G (grd (s 2)(s 8)))(R:derives G (row P s body x dx y dy)):
 derives G (goal N (s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 assert (I:derives G (ArithmeticGuardedArgumentEndpoint.input P (s 0)(s 1)(s 3)(s 2)(s 7)(s 8) body (s 4)(s 9))).
 { unfold ArithmeticGuardedArgumentEndpoint.input;repeat first [get R|exact Guard|apply and_intro]. }
 pose proof (ArithmeticGuardedSourceArgument.price _ _ _ _ _ _ _ _ _ _ _ _ I syn nor) as cap.
 rewrite <-(ArithmeticTermTowerBounds.iterate_add 4781 3669) in cap.
 eapply ArithmeticGuardedReadbackEndpoint.captured;[exact M|exact MN|exact incl|exact Guard| |exact R].
 apply and_intro;[|apply and_intro];eapply transitive;[exact cap|get pay|exact cap|get pay|exact cap|get pay].
Qed.
Theorem returned G e a b c r d i k w p wa wc wt wx v q j h u z P s body x dx y dy
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (Place:ArithmeticCapturedIntermediate.room G (at_model w) P (at_model b) v)
 (Guard:derives G (grd (s 2)(s 8)))(R:derives G (row P s body x dx y dy)):derives G (goal (at_model b)(s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 destruct Place as [M fromC toC syn0 nor0 syn nor witness store].
 destruct (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [MP dest incl sx no rs rn nd dc].
 pose proof (ArithmeticGuardedSourceReserve.beta_seed (4781+3669) ltac:(apply PeanoNat.Nat.leb_le;vm_compute;reflexivity) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as space.
 exact (at_funded _ _ _ _ _ _ _ _ _ _ M dest toC syn nor (ArithmeticGuardedSourceArgument.funded G b (4781+3669) v space) Guard R).
Qed.
End ArithmeticGuardedCapturedArgument.
Print Assumptions ArithmeticGuardedCapturedArgument.returned.
