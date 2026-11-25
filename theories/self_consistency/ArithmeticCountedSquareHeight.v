(** Pay for the two incompatible substitution orders in the counted
    prefix on one fixed-height tower. Estimate complex carriers in stages. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticFusedZeroBinderPrice ArithmeticSuperdevelopmentSubstitutionHeight ArithmeticCountedModelBounds ArithmeticRawSubstitutionModelSyntax
 ArithmeticInterchangeCarrier ArithmeticOffsetScopeOperations ArithmeticScopeCarrier ArithmeticStandardBounds ArithmeticSubstitutionSquareCapacity
 ArithmeticStandardChainSyntax ArithmeticStandardSubstitutionBudget ArithmeticWeakSubstitutionSetup ArithmeticWeakOffsetSetup ArithmeticExponentLaws.
Module ArithmeticCountedSquareHeight.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module C:=ArithmeticCountedModelBounds.ArithmeticCountedModelBounds.
Local Abbreviation one:=ArithmeticFusedZeroBinderPrice.one.
Local Abbreviation two:=ArithmeticFusedZeroBinderPrice.two.
Local Abbreviation offsets:=ArithmeticRawSubstitutionModelSyntax.offsets.
Definition completions X:=Add (ArithmeticInterchangeCarrier.limit X) (ArithmeticOffsetScopeOperations.limit X).
Lemma completions_sub X f:subst_term f (completions X)=completions (subst_term f X).
Proof. unfold completions;cbn [subst_term];rewrite C.interchange_subst,C.scope_offset_subst;reflexivity. Qed.
Lemma off_height:height (offsets (Var 0))=36. Proof. vm_compute;reflexivity. Qed.
Lemma com_height:height (completions (Var 0))=65. Proof. vm_compute;reflexivity. Qed.
Lemma head_height:height (ArithmeticWeakSubstitutionSetup.auxiliary_limit (Var 0))=74. Proof. vm_compute;reflexivity. Qed.
Lemma offset_height:height (ArithmeticWeakOffsetSetup.auxiliary_limit (Var 0) (Var 1))=74. Proof. vm_compute;reflexivity. Qed.
Lemma path_height:height (ArithmeticStandardBounds.limit (Var 0))=72. Proof. vm_compute;reflexivity. Qed.
Lemma nodes_height:height (C.nodes (Var 0))=83. Proof. vm_compute;reflexivity. Qed.
Local Opaque iterate.
Local Ltac grow H:=eapply transitive;[exact H|apply height_monotone;lia].
Local Ltac at_base:=apply increasing.
Definition compose G t s W i j (A:derives G (Le t (iterate i s))) (B:derives G (Le s (iterate j W))):derives G (Le t (iterate (i+j) W)).
Proof. rewrite iterate_add;eapply transitive;[exact A|apply monotone;exact B]. Defined.
Section Prices.
Variables (G:list formula) (W:term).
Definition raw:derives G (Le (C.raw W) (iterate 56 W)).
Proof. rewrite (iterate_add 2 54);apply sum_bound;[at_base|apply ArithmeticSuperdevelopmentSubstitutionHeight.scope]. Defined.
Definition offset:derives G (Le (C.offsets W) (iterate 92 W)).
Proof. rewrite (iterate_add 36 56);apply (one _ _ ArithmeticRawSubstitutionModelSyntax.offsets_subst off_height);exact raw. Defined.
Definition subbed:derives G (Le (C.sub W) (iterate 150 W)).
Proof. exact (compose _ _ _ _ 94 56 (ArithmeticSuperdevelopmentSubstitutionHeight.raw G (C.raw W)) raw). Defined.
Definition common:derives G (Le (C.common W) (iterate 463 W)).
Proof.
 assert (off:derives G (Le (C.completion W) (iterate 157 W))) by
 (rewrite (iterate_add 65 92);apply (one _ _ completions_sub com_height);exact offset).
 pose proof (compose _ _ _ _ 94 157 (ArithmeticSuperdevelopmentSubstitutionHeight.raw G (C.completion W)) off) as compact.
 pose proof (compose _ _ _ _ 54 251 (ArithmeticSuperdevelopmentSubstitutionHeight.scope G (C.compact W)) compact) as scopes.
 pose proof (compose _ _ _ _ 33 305 (ArithmeticSuperdevelopmentSubstitutionHeight.shift G (C.offset_scopes W)) scopes) as shifts.
 pose proof (compose _ _ _ _ 74 338 (ArithmeticSuperdevelopmentSubstitutionHeight.transport G (C.offset_shifts W)) shifts) as out.
 rewrite (iterate_add 2 461);apply sum_bound.
 - exact (compose _ _ _ _ 311 150 (ArithmeticSuperdevelopmentSubstitutionHeight.interchange G (C.sub W)) subbed).
 - grow out.
Defined.
Definition fields:derives G (Le (C.fields W) (iterate 154 W)).
Proof.
 rewrite (iterate_add 2 152);apply sum_bound;[grow subbed|rewrite (iterate_add 2 150);apply sum_bound;[at_base|]].
 eapply transitive with (t:=iterate 88 W);[rewrite (iterate_add 2 86);apply sum_bound;[at_base|rewrite (iterate_add 3 83);apply product_bound;[apply (one _ _ C.nodes_subst nodes_height),reflexive|at_base]]|apply height_monotone;lia].
Defined.
Definition normal:derives G (Le (C.normal W) (iterate 226 W)).
Proof.
 rewrite (iterate_add 2 224);apply sum_bound.
 - rewrite (iterate_add 74 150);apply (one _ _ ArithmeticWeakSubstitutionSetup.auxiliary_limit_subst head_height);exact subbed.
 - eapply transitive with (t:=iterate 168 W);[rewrite (iterate_add 2 166);apply sum_bound;[rewrite (iterate_add 74 92);apply (two _ _ ArithmeticWeakOffsetSetup.auxiliary_limit_subst offset_height);[grow raw|exact offset]|grow fields]|apply height_monotone;lia].
Defined.
Definition path_input X k (B:derives G (Le X (iterate k W))):derives G (Le (ArithmeticStandardBounds.limit (Succ(Add W X))) (iterate (72+(1+(2+k))) W)).
Proof. rewrite !iterate_add;apply (one _ _ ArithmeticStandardBounds.limit_subst path_height);eapply transitive;[apply ArithmeticExponentLaws.lower|apply (monotone 1),sum_bound;[at_base|exact B]]. Defined.
Definition tail:derives G (Le (ArithmeticStandardBounds.limit (C.normal W)) (iterate 298 W)).
Proof. rewrite (iterate_add 72 226);apply (one _ _ ArithmeticStandardBounds.limit_subst path_height);exact normal. Defined.
Definition std:derives G (Le (C.standard W) (iterate 300 W)).
Proof. rewrite (iterate_add 2 298);apply sum_bound;[grow (path_input _ _ offset)|exact tail]. Defined.
Definition path:derives G (Le (C.path W) (iterate 302 W)).
Proof. rewrite (iterate_add 2 300);apply sum_bound;[grow (path_input _ _ subbed)|exact std]. Defined.
Theorem square:derives G (Le (ArithmeticSubstitutionSquareCapacity.limit W) (iterate 471 W)).
Proof.
 unfold ArithmeticSubstitutionSquareCapacity.limit,ArithmeticStandardChainSyntax.carrier.
 rewrite (iterate_add 2 469);apply sum_bound;[grow (compose _ _ _ _ 54 150 (ArithmeticSuperdevelopmentSubstitutionHeight.scope G (C.sub W)) subbed)|].
 rewrite (iterate_add 2 467);apply sum_bound;[grow common|].
 rewrite (iterate_add 2 465);apply sum_bound;[grow normal|].
 rewrite (iterate_add 2 463);apply sum_bound;[grow path|grow std].
Qed.
End Prices.
End ArithmeticCountedSquareHeight.
Print Assumptions ArithmeticCountedSquareHeight.square.
