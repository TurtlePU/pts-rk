(** The returning beta row already contains the raw substitution, so its
    three readbacks pay directly for a normalized contractum readback. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticNeutralSquarePackages ArithmeticNeutralSquareHeights ArithmeticNeutralSquarePrice ArithmeticReadbackCommonChain ArithmeticSubstitutionSquareCapacity
 ArithmeticCountedSquareHeight ArithmeticElementaryForwardCapacity ArithmeticConstructedStandardReadbackSyntax.
Module ArithmeticCapturedSquarePrice.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation base B:=(ArithmeticReadbackCommonChain.limit (sx B)(nx B)).
Local Abbreviation paid:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation it:=iterate.
Local Opaque iterate ArithmeticReadbackCommonChain.limit ArithmeticSubstitutionSquareCapacity.limit.
Theorem bound G p v (W:derives G (Le (p 3)(it 1100 v)))(B:derives G (paid (p 0)(it 1100 v)))(A:derives G (paid (p 1)(it 1100 v)))(R:derives G (paid (p 2)(it 1100 v))):derives G (Le (ArithmeticNeutralSquarePackages.cost p)(it 3363 v)).
Proof.
 pose (K:=it 1100 v);pose (s:=Add (base(p 0))(base(p 1))).
 assert (ss:derives G (Le s (it 82 K))) by (rewrite (iterate_add 2 80);apply sum_bound;apply ArithmeticNeutralSquarePrice.chain;assumption).
 pose proof (ArithmeticCountedSquareHeight.compose _ _ _ _ 471 82 (ArithmeticCountedSquareHeight.square G s) ss) as sq.
 pose (t:=Add (ArithmeticSubstitutionSquareCapacity.limit s)(Add (base(p 2))(p 3))).
 assert (tt:derives G (Le t (it 555 K))).
 { rewrite (iterate_add 2 553);apply sum_bound;[exact sq|eapply transitive with (t:=it 82 K);[rewrite (iterate_add 2 80);apply sum_bound;[apply ArithmeticNeutralSquarePrice.chain;exact R|eapply transitive;[exact W|apply increasing]]|apply height_monotone;lia]]. }
 change (derives G (Le (ArithmeticElementaryForwardCapacity.limit (Add t (nx(p 2))))(it 3363 v))).
 unfold ArithmeticElementaryForwardCapacity.limit;rewrite ArithmeticNeutralSquareHeights.forward,(iterate_add 2263 1100),(iterate_add 1706 557);apply monotone;rewrite (iterate_add 2 555);apply sum_bound;[exact tt|eapply transitive;[eapply and_right;exact R|apply increasing]].
Qed.
End ArithmeticCapturedSquarePrice.
Print Assumptions ArithmeticCapturedSquarePrice.bound.
