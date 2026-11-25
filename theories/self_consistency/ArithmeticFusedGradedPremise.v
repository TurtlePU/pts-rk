(** The strict annotation call in each original binder matrix at an actual
    physical frame. Both the sort classifier and the replacement are chosen
    by the worker in the same bounded existential as residual validity. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticRelativeHornActions ArithmeticRelativeHornArguments
 ArithmeticTypingRowDescent ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureFrameFamily
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedEnvironmentWidth ArithmeticFusedSourceRange
 ArithmeticFusedGradedLookup ArithmeticFusedGradedFunding ArithmeticFusedGradedSource
 ArithmeticFusedGradedFamilyRoot ArithmeticFusedResidualResult.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerConstructionSetup ArithmeticHereditaryFunctionality
 ArithmeticHereditaryFunctionLeaves ArithmeticFusedBinderAssembly ArithmeticFusedFutureGuardedBinder
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedScopedPaths ArithmeticFusedInsertionPaths ArithmeticFusedResidualObservation.
Module ArithmeticFusedGradedPremise.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module Gd:=ArithmeticFusedGradedSource.ArithmeticFusedGradedSource.
Module I:=ArithmeticFusedFutureFamilyInstance.ArithmeticFusedFutureFamilyInstance.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module N:=ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation op b:=(if b : bool then N.typing_lambda else N.typing_product).
Local Abbreviation locals b:=(if b : bool then 11 else 12).
Local Abbreviation rank b:=(if b : bool then Var 7 else Var 6).
Local Abbreviation rule_fact O L k D t A:=(ArithmeticCheckerFacts.fact L (R.carrier O) (N.slot N.Typing) [k;D;t;A]).
Local Abbreviation family s v w Z:=(I.family s (source_depth v) (target_depth v) w (remaining v) Z).
Local Abbreviation seed:=ArithmeticFusedGradedFunding.seed.
Local Abbreviation root_state s v g:=(ArithmeticFusedGradedLookup.state (target s) (seed s) g (depth v) (context v)).
Local Abbreviation result s v g t A:=(ArithmeticFusedResidualResult.result (local s v)
 (ArithmeticFusedFutureGuardedFrame.worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) g t A).

Definition strict G s v w Z M budget j T L g t A (ready:C.ready G s v w Z)
 (ih:derives G (Gd.rows false (family s v w Z) (seed s) M budget j))
 (rows:derives G (R.state (origin s) j T L)) (bt:derives G (Le T (R.pool_limit (origin s))))
 (bl:derives G (Le L (R.pool_limit (origin s)))) (fact:derives G (rule_fact (origin s) L (arity v) (domain v) t A))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve (remaining v) M j) budget))
 (grade:derives G (Le (Add g j) (R.carrier (origin s))))
 (state:derives G (root_state s v g)) (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) t)):
 derives G (result s v g t A).
Proof.
 eapply ArithmeticFusedGradedFamilyRoot.use;[exact ready| |exact state|exact nf].
 exact (Gd.child_within G (family s v w Z) (seed s) M budget j T L (remaining v) g _ _ _ _ ih rows bt bl fact reach grade).
Defined.

Definition literal_domain G (lam:bool) R0 m L n x
 (h:derives G (ArithmeticRelativeHornActions.matrix (op lam) R0 m L n x)) :
 derives G (ArithmeticCheckerFacts.fact (up (locals lam) L) (up (locals lam) n)
   (N.slot N.Typing) [Var 0;Var 1;Var 2;sort (rank lam)]).
Proof. destruct lam.
 - exact (ArithmeticRelativeHornArguments.recursive_premise G N.typing_lambda R0 m L n x 0
     (N.slot N.Typing) [Var 0;Var 1;Var 2;sort (Var 7)] ltac:(cbn;lia) eq_refl h).
 - exact (ArithmeticRelativeHornArguments.recursive_premise G N.typing_product R0 m L n x 0
     (N.slot N.Typing) [Var 0;Var 1;Var 2;sort (Var 6)] ltac:(cbn;lia) eq_refl h).
Defined.

Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation world:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation point s v seed0 g:=(ArithmeticFusedResidualResult.point (local s v) (world s v) seed0 g).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition at_classifier G Q seed0 g n D u V B (same:derives G (Eq V B))
 (h:derives G (O.validity Q seed0 g (node Zero n D u V))) :
 derives G (O.validity Q seed0 g (node Zero n D u B)).
Proof.
 pose proof (eq_subst G V B (O.validity (W.ren Datatypes.S Q)
   (shift_term seed0) (shift_term g) (node Zero (shift_term n) (shift_term D) (shift_term u) (Var 0))) same) as move.
 unfold inst in move;rewrite !O.validity_sub,!ArithmeticFusedScopedPaths.node_sub,
   !ArithmeticFusedFutureGuardedFrame.parameters_inst,!ArithmeticEquality.instantiate_shift_term in move;exact (move h).
Defined.
Definition sorted G s v seed0 g a r u V (started:derives G (start s v))
 (out:derives G (point s v seed0 g a (sort r) u V)) :
 derives G (O.validity (world s v) seed0 g (node Zero (depth v) (context v) u (sort r))).
Proof.
 eapply at_classifier;[|exact (and_right _ _ _ (and_right _ _ _ out))].
 apply ArithmeticEquality.symmetry;eapply (ArithmeticHereditaryFunctionLeaves.sort_value _
   (ArithmeticFusedBinderAssembly.worker (K s)) (Succ Zero) (depth v) (env v) r V).
 - exact (ArithmeticFusedFutureGuardedBinder.functional _ _ _ started).
 - field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ out)))).
Defined.
Definition aligned G s v seed0 g t B b u V Y Ysort (started:derives G (start s v))
 (subject:derives G (point s v seed0 g t B u V))
 (classifier:derives G (point s v seed0 g B b Y Ysort)):
 derives G (O.validity (world s v) seed0 g (node Zero (depth v) (context v) u Y)).
Proof.
 eapply at_classifier;[|exact (and_right _ _ _ (and_right _ _ _ subject))].
 eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker (K s))
   (Succ Zero) (depth v) (env v) B V Y).
 - exact (ArithmeticFusedFutureGuardedBinder.functional _ _ _ started).
 - field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ subject)))).
 - field (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ classifier))).
Defined.

Section Binder.
Variables (G:list formula) (lam:bool) (original:setup) (k0 n0 available w Z:term) (coordinates:nat->term).
Let s:=move_setup (fun i=>locals lam+i) original.
Let v:=I.at_frame k0 n0 available coordinates (Var 0) (Var 1).
Variables (M budget j T L x g:term).
Definition annotation
 (matrix:derives G (ArithmeticRelativeHornActions.matrix (op lam) (syntax_table (origin original))
   (Succ (syntax_bound (origin original))) L (R.carrier (origin original)) x))
 (ready:C.ready G s v w Z)
 (ih:derives G (Gd.rows false (family s v w Z) (seed s) M budget j))
 (rows:derives G (R.state (origin s) j T (up (locals lam) L)))
 (bt:derives G (Le T (R.pool_limit (origin s)))) (bl:derives G (Le (up (locals lam) L) (R.pool_limit (origin s))))
 (reach:derives G (Le (ArithmeticFusedSourceRange.reserve available M j) budget))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (state:derives G (root_state s v g))
 (normal:derives G (ArithmeticFusedFutureFamilyBinder.normal s (Var 0)
   (binary (if lam then TLam else TPi) (Var 2) (Var 3)))) :
 derives G (result s v g (Var 2) (sort (rank lam))).
Proof.
 eapply (strict G s v w Z M budget j T (up (locals lam) L) g);[exact ready|exact ih|exact rows|exact bt|exact bl| |exact reach| |exact state|].
 - exact (literal_domain G lam _ _ _ _ _ matrix).
 - exact (and_left _ _ _ (Gd.child_grades G (family s v w Z) _ _ grade)).
 - exact (and_left _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v lam _ _ _
     (C.facts ready C.Started) normal)).
Defined.
End Binder.
End ArithmeticFusedGradedPremise.
Print Assumptions ArithmeticFusedGradedPremise.strict.
Print Assumptions ArithmeticFusedGradedPremise.annotation.
Print Assumptions ArithmeticFusedGradedPremise.sorted.
Print Assumptions ArithmeticFusedGradedPremise.aligned.
