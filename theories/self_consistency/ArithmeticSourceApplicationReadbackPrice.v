(** The original application path and its actual greedy suffix fit the
    existing 1100-row readback reserve. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticBinaryConstructors ArithmeticCheckerFacts ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceApplicationRawReadback ArithmeticSourceApplicationPrefix ArithmeticClauseFormula ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticTermTowerBounds ArithmeticSeededReadbackPrice ArithmeticFusedZeroBinderPrice ArithmeticCountedSquareHeight ArithmeticCountedModelBounds
 ArithmeticSourceSubstitutionPrefixModels ArithmeticSourceSubstitutionRawReadback ArithmeticSourceSubstitutionPrefixPoint ArithmeticReadbackCommonChain
 ArithmeticUniformSubstitutionReadback ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum
 ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticSourceModelWitnesses ArithmeticConstructedStandardReadbackSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticGreedyReadbackPrice ArithmeticTypedModelSyntax.
Module ArithmeticSourceApplicationReadbackPrice.
Import ListNotations StructuralCodes ArithmeticClauseFormula.ArithmeticClauseFormula ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation q:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation bill:=ArithmeticSourceApplicationRawReadback.bound.
Local Abbreviation app:=(ArithmeticCheckerProgram.binary TApp).
Local Abbreviation shrink:=ArithmeticGreedyBoundedEndpoint.seed.
Local Abbreviation run:=ArithmeticParallelPassBounds.runs.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation one:=ArithmeticFusedZeroBinderPrice.one.
Local Abbreviation two:=ArithmeticFusedZeroBinderPrice.two.
Local Opaque iterate.
Local Ltac grow h:=eapply transitive;[exact h|apply height_monotone;lia].
Local Ltac grow_base h:=eapply transitive;[exact h|apply increasing].

Definition source_height:=height (app (Var 0)(Var 1)).
Lemma source_small:source_height<=650. Proof. vm_compute;lia. Qed.
Lemma app_sub x y s:subst_term s (app x y)=app (subst_term s x)(subst_term s y).
Proof. reflexivity. Qed.
Definition site_bound G P v (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v)):
 derives G (Le (ArithmeticSourceApplicationPrefix.site P) (iterate 258 v)).
Proof. rewrite (iterate_add 2 256);apply sum_bound;[grow (ArithmeticSourceSubstitutionReadbackPrice.base_bound _ _ _ S0 N0)|apply monotone;exact N0]. Defined.
Theorem scalar G v p P n f d F x g X u r (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v))
 (df:derives G (ArithmeticTypedSourcePackets.read P n f d F)) (dx:derives G (ArithmeticTypedSourcePackets.read P n x g X))
 (E:derives G (ArithmeticGreedyBoundedEndpoint.extent (run v) u r)):
 derives G (Le (bill P (q v p) n f x d g u r) (iterate 958 v)).
Proof.
 pose (field:=ArithmeticSourceSubstitutionReadbackPrice.read_field G P).
 pose proof (transitive _ _ _ _ (field _ _ _ _ 0 df) N0) as bn.
 assert (b:derives G (Le (shrink n u) (iterate 386 v))).
 { rewrite (iterate_add 85 301);apply (two _ _ ArithmeticGreedyLocalPrice.seed_sub ArithmeticGreedyLocalPrice.seed_height);[grow_base bn|apply ArithmeticGreedyLocalPrice.endpoint;eapply and_left;exact E]. }
 pose proof (ArithmeticSourceModelWitnesses.carriers G _ _ b) as M;rewrite <-(iterate_add 256 386) in M.
 rewrite (iterate_add 308 650);apply ArithmeticSeededReadbackPrice.limit.
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];cbn [nth].
 - grow (ArithmeticTypedSourceSuperReplayHeight.graph G v).
 - grow (ArithmeticTypedSourceSuperReplayHeight.syntax G v).
 - grow (ArithmeticTypedSourceGreedyReplay.forms_price G v).
 - grow (site_bound _ _ _ S0 N0).
 - grow (and_left _ _ _ M).
 - grow (and_right _ _ _ M).
 - grow_base bn.
 - eapply transitive with (t:=iterate source_height v);[apply (two _ _ app_sub eq_refl);[exact (transitive _ _ _ _ (field _ _ _ _ 1 df) N0)|exact (transitive _ _ _ _ (field _ _ _ _ 1 dx) N0)]|apply height_monotone;exact source_small].
 - eapply transitive with (t:=iterate 2 v);[apply sum_bound;[exact (transitive _ _ _ _ (field _ _ _ _ 2 df) N0)|exact (transitive _ _ _ _ (field _ _ _ _ 2 dx) N0)]|apply height_monotone;lia].
 - eapply transitive;[eapply and_right;exact E|grow (ArithmeticTypedSourceSuperReplayHeight.graph G v)].
 - destruct i;apply zero.
Qed.
Theorem total G v p P n f d F x g X u r (S0:derives G (Le (syntax_bound P) v)) (N0:derives G (Le (normal_bound P) v))
 (df:derives G (ArithmeticTypedSourcePackets.read P n f d F)) (dx:derives G (ArithmeticTypedSourcePackets.read P n x g X))
 (E:derives G (ArithmeticGreedyBoundedEndpoint.extent (run v) u r)):
 derives G (let B:=bill P (q v p) n f x d g u r in And (Le (sx B) (iterate 1100 v)) (Le (nx B) (iterate 1100 v))).
Proof.
 pose proof (scalar _ v p P _ _ _ _ _ _ _ _ _ S0 N0 df dx E) as b;apply and_intro.
 - eapply transitive with (t:=iterate (58+958) v);[rewrite iterate_add;apply (one _ _ ArithmeticConstructedStandardReadbackSyntax.syntax_bound_subst ArithmeticGreedyLocalPrice.syntax_height);exact b|apply height_monotone;lia].
 - eapply transitive with (t:=iterate (132+958) v);[rewrite iterate_add;apply (one _ _ ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst ArithmeticGreedyLocalPrice.normal_height);exact b|apply height_monotone;lia].
Qed.
End ArithmeticSourceApplicationReadbackPrice.
Print Assumptions ArithmeticSourceApplicationReadbackPrice.total.
