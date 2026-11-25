(** All three source readback packages and the raw interchange fit under the
    reserve on the literal beta rule. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticCountedSquareHeight ArithmeticSourceSubstitutionReadbackPrice ArithmeticNeutralSquareHeights
 ArithmeticNeutralInterchangeSquare ArithmeticNeutralSquarePackages ArithmeticReadbackCommonChain ArithmeticConstructedStandardReadbackSyntax
 ArithmeticUniformSubstitutionReadback ArithmeticElementarySubstitutionReadbackSyntax ArithmeticElementaryForwardCapacity ArithmeticSubstitutionInterchangeModelBounds.
Module ArithmeticNeutralSquarePrice.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation base B:=(ArithmeticReadbackCommonChain.limit (sx B)(nx B)).
Local Abbreviation out:=ArithmeticSubstitutionInterchangeModelBounds.output.
Local Abbreviation cost:=ArithmeticNeutralInterchangeSquare.cost.
Local Abbreviation compose:=ArithmeticCountedSquareHeight.compose.
Local Opaque iterate sx nx out ArithmeticSubstitutionSquareCapacity.ArithmeticSubstitutionSquareCapacity.limit ArithmeticReadbackCommonChain.ArithmeticReadbackCommonChain.limit.
Definition paid B v:=And (Le (sx B) v)(Le (nx B) v).
Definition chain G B v (H:derives G (paid B v)):derives G (Le (base B) (iterate 80 v)).
Proof. apply (ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticUniformSubstitutionReadback.readback_limit_subst ArithmeticSourceSubstitutionReadbackPrice.base_height);[eapply and_left|eapply and_right];exact H. Defined.
Local Ltac grow H:=eapply transitive;[exact H|apply height_monotone;lia].
Local Ltac grow_base H:=eapply transitive;[exact H|apply increasing].
Theorem cost_bound G p W v (O:derives G (Le (out W) v)) (B:derives G (paid (p 0) v)) (A:derives G (paid (p 1) v))(R:derives G (paid (p 2) v)):derives G (Le (cost p W) (iterate 2263 v)).
Proof.
 pose (src:=Add (base(p 0))(base(p 1))).
 assert (s:derives G (Le src (iterate 82 v))) by (rewrite (iterate_add 2 80);apply sum_bound;apply chain;assumption).
 pose proof (compose G _ _ _ 471 82 (ArithmeticCountedSquareHeight.square G src) s) as square.
 pose (target:=Add (ArithmeticSubstitutionSquareCapacity.ArithmeticSubstitutionSquareCapacity.limit src)(Add (base(p 2))(out W))).
 assert (t:derives G (Le target (iterate 555 v))).
 { rewrite (iterate_add 2 553);apply sum_bound;[exact square|].
   eapply transitive with (t:=iterate 82 v);[rewrite (iterate_add 2 80);apply sum_bound;[apply chain;exact R|grow_base O]|apply height_monotone;lia]. }
 change (derives G (Le (ArithmeticElementaryForwardCapacity.limit (Add target (nx(p 2)))) (iterate 2263 v))).
 unfold ArithmeticElementaryForwardCapacity.limit;rewrite ArithmeticNeutralSquareHeights.forward,(iterate_add 1706 557);apply monotone.
 rewrite (iterate_add 2 555);apply sum_bound;[exact t|grow_base (and_right _ _ _ R)].
Qed.
Theorem source_reserve G p W v (C:derives G (Le W (iterate 256 v))) (B:derives G (paid (p 0) (iterate 1150 v))) (A:derives G (paid (p 1) (iterate 1150 v)))(R:derives G (paid (p 2) (iterate 1150 v))):derives G (Le (cost p W) (iterate 3413 v)).
Proof.
 rewrite (iterate_add 2263 1150);apply cost_bound;try assumption.
 eapply transitive with (t:=iterate (249+256) v);[rewrite iterate_add;apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticSubstitutionInterchangeModelBounds.output_subst ArithmeticNeutralSquareHeights.interchange);exact C|apply height_monotone;lia].
Qed.
End ArithmeticNeutralSquarePrice.
Print Assumptions ArithmeticNeutralSquarePrice.source_reserve.
