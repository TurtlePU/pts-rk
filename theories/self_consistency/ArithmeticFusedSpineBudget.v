(** The affine telescope and its shifted map require 42 exponentials
    uniformly in the number of processed arguments. The source observer
    only checks heads bounded by original data and the growing context.
    The larger workspace pays for the comparison and the two flat calls. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticStructuralCallBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryProgram ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds ArithmeticPairSquaring ArithmeticEnvironmentShiftPolynomial
 ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticWorkerBodyRankOneResult ArithmeticFusedRankOneReplaceBound ArithmeticWorkerConstructionSetup ArithmeticFusedZeroVisibleBudget
 ArithmeticFusedSpineReplay ArithmeticFusedSpineTelescope ArithmeticFusedSpineExtension ArithmeticFusedSpineTyping ArithmeticFusedSpineTrace ArithmeticFusedSpineComparison
 ArithmeticFusedSpineAllowance ArithmeticFusedSpineAdvance ArithmeticFusedSpineIteration ArithmeticFusedSpineLength ArithmeticUniformRawReplacement ArithmeticScopeCarrier ArithmeticSupportedLiftResult.
Module ArithmeticFusedSpineBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedSpineLength.ArithmeticFusedSpineLength.
Local Abbreviation src:=ArithmeticWorkerConstructionSetup.source.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation spare:=ArithmeticFusedSpineIteration.spare.
Local Abbreviation square:=ArithmeticPairSquaring.square.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition cost w root:=Add (spare w root) (square (limit w root)).
Lemma seed_sub w root s:subst_term s (seed w root)=seed (subst_term s w) (subst_term s root).
Proof. unfold seed,ArithmeticNumericEnvelopes.ambient,base;rewrite ArithmeticNumericEnvelopes.exponent_subst;cbn [subst_term];rewrite ArithmeticWorkerBodyRankOneResult.code_subst;reflexivity. Qed.
Lemma cost_sub w root s:subst_term s (cost w root)=cost (subst_term s w) (subst_term s root).
Proof. unfold cost,spare,limit;cbn [subst_term];rewrite ArithmeticPairSquaring.square_subst;cbn [subst_term];rewrite !ArithmeticRawExponentBudget.exponent_subst,!seed_sub;reflexivity. Qed.
Definition price G w root B (W:derives G (Le w B)) (R:derives G (Le root B)):
 derives G (Le (cost w root) (ArithmeticTermTowerBounds.iterate 42 B)).
Proof.
 pose (s:=fun i:nat=>match i with 0=>w|_=>root end).
 pose proof (ArithmeticTermTowerBounds.expression_bound (cost (Var 0) (Var 1)) G s B ltac:(intros [|i];[exact W|exact R])) as H.
 rewrite cost_sub in H;exact H.
Defined.
Definition rooms I P O S N T z m B (f:nat->term):=let K:=src P in And (ArithmeticFusedSpineReplay.resources O K T z)
 (And (ArithmeticFusedSpineComparison.resources I P N K m (f 2) (f 6)) (And (ArithmeticFusedSpineTrace.resources I P N O m)
 (And (ArithmeticFusedSpineExtension.support P N m) (And (ArithmeticFusedSpineTyping.observer S N)
 (And (Le (syntax_bound O) m) (And (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound K))
 (And (Le (ArithmeticFusedSpineTelescope.get_limit m) (worker_bound K))
 (And (Le (Succ z) m) (And (Le (ArithmeticUniformRawReplacement.size z) m) (And (Le (ArithmeticTermTowerBounds.iterate 42 B) m)
 (And (Le (ext m fresh) (worker_bound K)) (And (Le (invoke Scope [Succ z;Add z z]) (syntax_bound O))
 (And (Le (invoke Scope [Succ z;fresh]) (syntax_bound N)) (Le (invoke Context [Succ z;ext z (Add z z)]) (syntax_bound O))))))))))))))).
Definition attach G I P O S N T z m B f w root j
 (M:derives G (rooms I P O S N T z m B f)) (A:derives G (ArithmeticFusedSpineAdvance.earlier O P T z f))
 (OP:derives G (ArithmeticFusedSpineAdvance.operation O P N m f))
 (F:derives G (ArithmeticFusedSpineAllowance.fits O (src P) S m f))
 (ST:derives G (state w root j (f 7) (f 1) (f 4))) (U:derives G (Le (f 6) (ArithmeticWorkerBodyRankOneResult.code w)))
 (W:derives G (Le w B)) (ROOT:derives G (Le root B)) (Z:derives G (Le (limit w root) z)):
 derives G (ArithmeticFusedSpineIteration.result O P S m f w root j).
Proof.
 pose (K:=src P). pose proof (values _ _ _ _ _ _ _ ST) as V.
 assert (CZ:derives G (Le (f 1) z)) by (eapply transitive;[do 2 eapply and_right in V;get V|exact Z]).
 assert (costm:derives G (Le (cost w root) m)) by (eapply transitive;[exact (price _ _ _ _ W ROOT)|get M]).
 assert (extm:derives G (Le (ext (f 4) (f 6)) m)) by (eapply transitive;[apply (ArithmeticFusedSpineIteration.reserve _ _ _ _ _ _ _ _ ST U)|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact costm]]).
 assert (MK:derives G (conditions K)) by (do 3 eapply and_left;exact M).
 assert (shift:derives G (ArithmeticSupportedLiftResult.shifted K (f 4) (f 5))) by (get OP).
 assert (mapm:derives G (Le (f 5) m)).
 { eapply transitive;[exact (ArithmeticEnvironmentShiftPolynomial.bound G (syntax_bound K) (worker_bound K) (syntax_table K) (worker_table K) _ _
 (original_model _ _ MK) (worker_model _ _ MK) shift)|].
   eapply transitive;[|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact costm]];apply ArithmeticPairSquaring.monotone;do 3 eapply and_right;exact V. }
 assert (visible:derives G (ArithmeticFusedZeroVisibleBudget.fields z (f 2) (f 0) (f 4) (f 7) (f 8))) by (get A).
 assert (depth:derives G (Le (Succ (f 0)) (Succ z))) by (apply ArithmeticSuccessorDeductions.successor_monotone;get visible).
 assert (terms:derives G (Le (Add (f 7) (f 8)) (Add z z))) by (apply ArithmeticAdditionOrder.monotone;get visible).
 assert (R:derives G (ArithmeticFusedSpineAdvance.resource I P O S N T z m f)).
 { unfold ArithmeticFusedSpineAdvance.resource. do 8 (apply and_intro;[get M|]).
   apply and_intro;[apply ArithmeticCallBounds.forget_successor;get M|apply and_intro;[get M|apply and_intro;[eapply transitive;[exact depth|get M]|]]].
   apply and_intro;[exact extm|apply and_intro;[exact mapm|]].
   apply and_intro;[eapply transitive with (t:=ext m fresh);[unfold binary,unary;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]|get M]|].
   apply and_intro;[eapply transitive with (t:=invoke Scope [Succ z;Add z z]);[|get M]|apply and_intro;
      [eapply transitive with (t:=invoke Scope [Succ z;fresh]);[|get M]|eapply transitive with (t:=invoke Context [Succ z;ext z (Add z z)]);[|get M]]];
      unfold invoke,binary,unary;repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 exact (ArithmeticFusedSpineIteration.carry _ _ _ _ _ _ _ _ _ (ArithmeticFusedSpineAllowance.next _ _ _ _ _ _ _ _ _ _ R A OP F) ST U).
Defined.
Definition next G I P O S N T z m B f w root j SV R W V n k E t
 (M:derives G (rooms I P O S N T z m B f)) (A:derives G (ArithmeticFusedSpineAdvance.earlier O P T z f)) (OP:derives G (ArithmeticFusedSpineAdvance.operation O P N m f))
 (F:derives G (ArithmeticFusedSpineAllowance.fits O (src P) S m f)) (ST:derives G (state w root j (f 7) (f 1) (f 4)))
 (ARG:derives G (ArithmeticFusedRankOneReplaceBound.input SV R W V w n k E t (f 6))) (data:derives G (Le w B)) (start:derives G (Le root B)) (Z:derives G (Le (limit w root) z)):
 derives G (ArithmeticFusedSpineIteration.result O P S m f w root j).
Proof. eapply attach;[exact M|exact A|exact OP|exact F|exact ST|exact (ArithmeticFusedRankOneReplaceBound.bound _ _ _ _ _ _ _ _ _ _ _ ARG)|exact data|exact start|exact Z]. Defined.
End ArithmeticFusedSpineBudget.
Print Assumptions ArithmeticFusedSpineBudget.price.
Print Assumptions ArithmeticFusedSpineBudget.next.
