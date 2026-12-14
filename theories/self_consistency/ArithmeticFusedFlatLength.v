(** A genuinely computed future sibling pays for the length and comparison
    bounds of the entire shrinking rank-one spine at the original ceiling. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureRankOne ArithmeticFusedFutureRankOneResult ArithmeticJointApplicationBounds
 ArithmeticFusedRankOneReplaceBound ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneOrigin ArithmeticFusedSpineOrigin ArithmeticFusedSpineLength
 ArithmeticFusedFlatRequest ArithmeticFusedZeroSelection ArithmeticUniformRawReplacement ArithmeticPairSquaring ArithmeticJointEnvironment
 ArithmeticTypingOffsetParameters ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentBridge ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticFusedFutureEnvironmentStep.
Module ArithmeticFusedFlatLength.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation size:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation len:=ArithmeticFusedSpineLength.state.
Local Abbreviation max:=ArithmeticFusedFlatRequest.maximum.
Local Abbreviation upper:=ArithmeticFusedSpineLength.limit.
Local Abbreviation sc N n t:=(ArithmeticCheckerFacts.fact (syntax_table N)(Succ (syntax_bound N)) Scope [n;t]).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition price G P N B t T u V L
 (R:derives G (ArithmeticFusedFutureComputedEntry.resources P N B t T)) (U:derives G (ArithmeticFusedFutureComputedEntry.joined P t T u V))
 (E:derives G (ArithmeticJointEnvironment.environment (source P)(target P)(target P) L one (arity P)(domain P)(depth P)(context P)(env P))):
 derives G (And (Le u (size (ceiling P))) (Le V (size (ceiling P)))).
Proof.
 pose proof (and_left _ _ _ R) as m. pose proof (and_left _ _ _ m) as m0. pose proof (and_left _ _ _ m0) as fixe.
 assert (ml:derives G (ArithmeticOffsetEnvironmentSetup.conditions (maps P))) by (get fixe).
 pose proof (ArithmeticOffsetEnvironmentBridge.zero_fact _ (maps P)(depth P)(arity P)(env P) ml ltac:(get m)) as id.
 assert (be:derives G (Le (env P)(ceiling P))) by (eapply transitive;[exact (ArithmeticOffsetEnvironmentCoherenceSyntax.map_field _ _ Zero (env P)(env P) 2 id)|get m0]).
 assert (bn:derives G (Le (depth P)(ceiling P))) by (eapply transitive with (t:=Add (depth P)(ArithmeticTypingOffsetParameters.amount (prefixes P)));[apply ArithmeticAdditionCancellation.extend_right|get m0]).
 pose proof (and_left _ _ _ (and_right _ _ _ R)) as fixed. pose proof (and_left _ _ _ U) as out.
 pose proof (ArithmeticFusedFutureComputedEntry.inputs_base G P N B t T R) as st.
 assert (mj:derives G (conditions (target P))) by (pose proof (and_left _ _ _ (and_right _ _ _ m0)) as targets;get targets).
 assert (once:forall a x,derives G (sc (target P)(arity P) a)->derives G (Le a (ceiling P))->derives G (replaced (target P) one (depth P)(env P) a x)->derives G (Le x (size (ceiling P)))).
 { intros a x sa ba rep.
   pose proof (ArithmeticHereditaryNormal.replace_normal G (target P) one (depth P)(env P) a x mj rep ltac:(get E)) as nf.
   pose proof (ArithmeticWorkerBodyRankOneOrigin.scoped G (target P)(depth P) x mj
     (ArithmeticJointApplicationBounds.worker_field G (target P) ArithmeticHereditaryProgram.Replace [one;depth P;env P;a;x] 1 rep)
     (ArithmeticJointApplicationBounds.worker_field G (target P) ArithmeticHereditaryProgram.Replace [one;depth P;env P;a;x] 4 rep) nf) as sx.
   eapply (ArithmeticFusedRankOneReplaceBound.bound G (syntax_bound (target P))(syntax_table (target P))(worker_bound (target P))(worker_table (target P))(ceiling P)(depth P)(arity P)(env P) a x).
   unfold ArithmeticFusedRankOneReplaceBound.input;do 8 (apply and_intro;[first [exact (original_model _ _ mj)|exact (worker_model _ _ mj)|assumption|get E]|]);exact rep. }
 apply and_intro;[eapply (once t u)|eapply (once T V)];first [get fixed|get st|get out].
Qed.
Definition next G P N B t T u V L O K root j k C E F pt pT b X Z A body cod m z
 (R:derives G (ArithmeticFusedFutureComputedEntry.resources P N B t T)) (U:derives G (ArithmeticFusedFutureComputedEntry.joined P t T u V))
 (EV:derives G (ArithmeticJointEnvironment.environment (source P)(target P)(target P) L one (arity P)(domain P)(depth P)(context P)(env P)))
 (H:derives G (len (ceiling P) root j pt C E))
 (D:derives G (ArithmeticFusedSpineOrigin.fields O K k C (depth P) E F pt pT b X Z A body cod)):
 derives G (And (len (ceiling P) root (Succ j) body (ext C A)(ext E u))
 (And (Le (max m z (ext E u))(max m z (upper (ceiling P) root))) (Le V (size (ceiling P))))).
Proof.
 pose proof (price G P N B t T u V L R U EV) as pair.
 pose proof (ArithmeticFusedSpineLength.origin G O K (ceiling P) root j k C (depth P) E F pt pT b X Z A body cod u H D (and_left _ _ _ pair)) as step.
 apply and_intro;[exact step|apply and_intro;[|get pair]].
 pose proof (ArithmeticFusedSpineLength.values G (ceiling P) root (Succ j) body (ext C A)(ext E u) step) as bounds.
 unfold max,ArithmeticFusedZeroSelection.sum;cbn [fold_right].
 apply ArithmeticAdditionOrder.right_monotone. apply ArithmeticAdditionOrder.left_monotone,ArithmeticPairSquaring.monotone;get bounds.
Qed.
End ArithmeticFusedFlatLength.
Print Assumptions ArithmeticFusedFlatLength.next.
