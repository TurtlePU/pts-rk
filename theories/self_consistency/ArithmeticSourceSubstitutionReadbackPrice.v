(** The source reserve covers the readback of the literal raw substitution,
    including the prefix that reduces its argument at every occurrence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticTermTowerBounds ArithmeticSeededReadbackPrice ArithmeticFusedZeroBinderPrice ArithmeticCountedSquareHeight ArithmeticCountedModelBounds
 ArithmeticSourceSubstitutionPrefixModels ArithmeticSourceSubstitutionRawReadback ArithmeticSourceSubstitutionPrefixPoint ArithmeticReadbackCommonChain
 ArithmeticUniformSubstitutionReadback ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum
 ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticSourceModelWitnesses ArithmeticConstructedStandardReadbackSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticGreedyReadbackPrice ArithmeticTypedModelSyntax.
Module ArithmeticSourceSubstitutionReadbackPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation prefix:=ArithmeticSourceSubstitutionPrefixModels.site.
Local Abbreviation count:=ArithmeticSourceSubstitutionPrefixModels.limit.
Local Abbreviation base:=ArithmeticSourceSubstitutionPrefixModels.base.
Local Abbreviation q:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation splice:=ArithmeticSourceSubstitutionRawReadback.splice.
Local Abbreviation raw:=ArithmeticSourceSubstitutionRawReadback.raw.
Local Abbreviation bill:=ArithmeticSourceSubstitutionRawReadback.bound.
Local Abbreviation shrink:=ArithmeticGreedyBoundedEndpoint.seed.
Local Abbreviation run:=ArithmeticParallelPassBounds.runs.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation one:=ArithmeticFusedZeroBinderPrice.one.
Local Abbreviation two:=ArithmeticFusedZeroBinderPrice.two.
Local Abbreviation compose:=ArithmeticCountedSquareHeight.compose.
Local Opaque iterate.
Local Ltac grow h:=eapply transitive;[exact h|apply height_monotone;lia].
Local Ltac grow_base h:=eapply transitive;[exact h|apply increasing].
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Lemma base_height:height (ArithmeticReadbackCommonChain.limit (Var 0)(Var 1))=80. Proof. vm_compute;reflexivity. Qed.
Definition base_bound G P v (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v)):derives G (Le (base P) (iterate 80 v)).
Proof. apply (two _ _ ArithmeticUniformSubstitutionReadback.readback_limit_subst base_height);assumption. Defined.
Definition prefix_bound G P a v p (B:derives G (Le (base P) (iterate 80 v))) (W:derives G (Le (a 0) v)):
 derives G (Le (prefix P (splice a (q v p) Zero)) (iterate 553 v)).
Proof.
 rewrite (iterate_add 2 551);apply sum_bound.
 - exact (compose _ _ _ _ 471 80 (ArithmeticCountedSquareHeight.square G (base P)) B).
 - eapply transitive with (t:=iterate 234 v);[rewrite (iterate_add 2 232);apply sum_bound;[grow_base W|apply ArithmeticTypedSourceSuperReplayHeight.syntax]|apply height_monotone;lia].
Defined.
Definition count_bound G P a v (B:derives G (Le (base P) (iterate 80 v))) (D:derives G (Le (a 11) v)) (X:derives G (Le (a 12) v)):
 derives G (Le (count P a) (iterate 168 v)).
Proof.
 rewrite (iterate_add 2 166);apply sum_bound;[grow_base D|rewrite (iterate_add 3 163);apply product_bound;[rewrite (iterate_add 83 80);apply (one _ _ ArithmeticCountedModelBounds.nodes_subst ArithmeticCountedSquareHeight.nodes_height);exact B|grow_base X]].
Defined.
Definition read_field G P n t d u i (H:derives G (ArithmeticTypedSourcePackets.read P n t d u)):derives G (Le (nth i [n;t;d;u] Zero) (normal_bound P)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [n;t;d;u] i H). Defined.
Theorem scalar G v p P a u r (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v))
 (W:derives G (Le (a 0) v)) (D:derives G (raw P a)) (E:derives G (ArithmeticGreedyBoundedEndpoint.extent (run v) u r)):
 derives G (Le (bill P a (q v p) u r) (iterate 958 v)).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ D))) as children.
 pose proof (and_left _ _ _ children) as body;pose proof (and_right _ _ _ children) as arg.
 pose proof (transitive _ _ _ _ (read_field _ _ _ _ _ _ 0 arg) N0) as n.
 pose proof (transitive _ _ _ _ (read_field _ _ _ _ _ _ 2 body) N0) as dt.
 pose proof (transitive _ _ _ _ (read_field _ _ _ _ _ _ 2 arg) N0) as dx.
 assert (s:derives G (Le (a 9) v)).
 { eapply transitive;[|exact W];apply ArithmeticDiscreteOrder.reflects;apply (ArithmeticCheckerFacts.field_bound G (a 1) (Succ(a 0)) ArithmeticCheckerProgram.Substitute [Zero;a 5;a 7;a 9] 3);get D. }
 assert (b:derives G (Le (shrink (a 4) u) (iterate 386 v))).
 { rewrite (iterate_add 85 301);apply (two _ _ ArithmeticGreedyLocalPrice.seed_sub ArithmeticGreedyLocalPrice.seed_height);[grow_base n|apply ArithmeticGreedyLocalPrice.endpoint;eapply and_left;exact E]. }
 pose proof (ArithmeticSourceModelWitnesses.carriers G _ _ b) as M;rewrite <-(iterate_add 256 386) in M.
 pose proof (base_bound G P v S0 N0) as base80.
 rewrite (iterate_add 308 650);apply ArithmeticSeededReadbackPrice.limit.
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];cbn [nth].
 - grow (ArithmeticTypedSourceSuperReplayHeight.graph G v).
 - grow (ArithmeticTypedSourceSuperReplayHeight.syntax G v).
 - grow (ArithmeticTypedSourceGreedyReplay.forms_price G v).
 - grow (prefix_bound _ _ _ _ p base80 W).
 - grow (and_left _ _ _ M).
 - grow (and_right _ _ _ M).
 - grow_base n.
 - grow_base s.
 - grow (count_bound _ _ a _ base80 dt dx).
 - eapply transitive;[eapply and_right;exact E|grow (ArithmeticTypedSourceSuperReplayHeight.graph G v)].
 - destruct i;apply zero.
Qed.
Theorem total G v p P a u r (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v))
 (W:derives G (Le (a 0) v)) (D:derives G (raw P a)) (E:derives G (ArithmeticGreedyBoundedEndpoint.extent (run v) u r)):
 derives G (let B:=bill P a (q v p) u r in And (Le (sx B) (iterate 1100 v)) (Le (nx B) (iterate 1100 v))).
Proof.
 pose proof (scalar _ v p P a u r S0 N0 W D E) as b;apply and_intro.
 - eapply transitive with (t:=iterate (58+958) v);[rewrite iterate_add;apply (one _ _ ArithmeticConstructedStandardReadbackSyntax.syntax_bound_subst ArithmeticGreedyLocalPrice.syntax_height);exact b|apply height_monotone;lia].
 - eapply transitive with (t:=iterate (132+958) v);[rewrite iterate_add;apply (one _ _ ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst ArithmeticGreedyLocalPrice.normal_height);exact b|apply height_monotone;lia].
Qed.
End ArithmeticSourceSubstitutionReadbackPrice.
Print Assumptions ArithmeticSourceSubstitutionReadbackPrice.total.
