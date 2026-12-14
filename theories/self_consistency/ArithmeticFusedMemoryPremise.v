(** Strict function and argument calls at one physical application frame.
    Both calls use actual rows of the preceding literal table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticRelativeHornActions ArithmeticRelativeHornArguments
 ArithmeticHereditaryNormalSetup ArithmeticNormalViews ArithmeticBinaryConstructors ArithmeticNormalAtomicView
 ArithmeticAtomicNormalPromotion ArithmeticTypingRowDescent ArithmeticFusedFutureSourceNormality
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyInstance
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureGuardedFrame ArithmeticFusedEnvironmentWidth
 ArithmeticFusedSourceRange ArithmeticFusedGradedLookup ArithmeticFusedGradedFunding ArithmeticFusedGradedSource
 ArithmeticFusedApplicationRange ArithmeticFusedFutureSourceMemory ArithmeticFusedMemorySource ArithmeticFusedMemoryResult
 ArithmeticFusedMemoryFamily ArithmeticFusedGradedFamily ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyActions
 ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureWindow ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticOffsetIdentityBudget ArithmeticFusedFutureComputedEntry ArithmeticFusedMemoryLeaf
 ArithmeticFusedFutureMemoryBinder ArithmeticFusedFutureBinderReturn ArithmeticSupportedLiftResult.
Module ArithmeticFusedMemoryPremise.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0:=ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module I:=ArithmeticFusedFutureFamilyInstance.ArithmeticFusedFutureFamilyInstance.
Module N:=ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Module M:=ArithmeticFusedMemorySource.ArithmeticFusedMemorySource.
Module MF:=ArithmeticFusedMemoryFamily.ArithmeticFusedMemoryFamily.
Local Abbreviation seed:=ArithmeticFusedGradedFunding.seed.
Local Abbreviation family s v w Z:=(I.family s (source_depth v) (target_depth v) w (remaining v) Z).
Local Abbreviation state s v g:=(ArithmeticFusedGradedLookup.state (target s) (seed s) g (depth v) (context v)).
Local Abbreviation mem:=ArithmeticFusedFutureSourceMemory.memory.
Local Abbreviation normal:=ArithmeticFusedFutureFamilyBinder.normal.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation result O s v g:=(ArithmeticFusedMemoryResult.result O (source s) (tick v) (local s v)
 (worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) (seed s) g).
Local Abbreviation row O L k D t A:=(ArithmeticCheckerFacts.fact L (R.carrier O) (N.slot N.Typing) [k;D;t;A]).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).

Definition strict G O s v w Z M0 budget j T L g t A (ready:C.ready G s v w Z)
 (ih:derives G (M.rows false (family s v w Z) (M.Retained (seed s) O) M0 budget j))
 (rows:derives G (R.state (origin s) j T L)) (bt:derives G (Le T (R.pool_limit (origin s))))
 (bl:derives G (Le L (R.pool_limit (origin s)))) (fact:derives G (row (origin s) L (arity v) (domain v) t A))
 (reach:derives G (Le (S0.reserve (remaining v) M0 j) budget)) (grade:derives G (Le (Add g j) (R.carrier (origin s))))
 (st:derives G (state s v g)) (kept:derives G (mem O s v)) (nf:derives G (normal s (arity v) t)):
 derives G (result O s v g t A).
Proof.
 eapply (MF.use_concrete G O s v w Z ready g t A);[|exact st|exact kept|exact nf].
 exact (M.child_within G (family s v w Z) (M.Retained (seed s) O) M0 budget j T L
   (remaining v) g (arity v) (domain v) t A ih rows bt bl fact reach grade).
Defined.

Definition literal_function G R0 m L n x
 (h:derives G (ArithmeticRelativeHornActions.matrix N.typing_application R0 m L n x)):
 derives G (ArithmeticCheckerFacts.fact (up 15 L) (up 15 n) (N.slot N.Typing) [Var 0;Var 1;Var 2;pi (Var 4) (Var 5)]).
Proof. exact (ArithmeticRelativeHornArguments.recursive_premise G N.typing_application R0 m L n x 0
 (N.slot N.Typing) [Var 0;Var 1;Var 2;pi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl h). Defined.

(** Invert source normality without imposing typing or induction hypotheses
    for the three other application children. *)
Definition operands_normal G s v f t (started:derives G (start s v)) (nf:derives G (normal s (arity v) (app f t))):
 derives G (And (normal s (arity v) f) (normal s (arity v) t)).
Proof.
 pose proof (and_right _ _ _ (ArithmeticFusedFutureSourceNormality.models G s v started)) as model.
 pose proof (ArithmeticNormalAtomicView.normal_atomic G TApp _ _ _ _ _ (arity v) _ ltac:(discriminate) model nf) as atomic.
 pose proof (ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ (arity v) f t model atomic) as child.
 apply and_intro;[eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact model|eapply and_left;exact child]|eapply and_right;exact child].
Defined.
Section Application.
Variables (G:list formula) (O:parameters) (original:setup) (k0 n0 available w Z:term) (a:nat->term).
Let s:=move_setup (fun i=>15+i) original.
Let v:=I.at_frame k0 n0 available a (Var 0) (Var 1).
Variables (j M0 budget T L x g:term).
Definition operands
 (matrix:derives G (ArithmeticRelativeHornActions.matrix N.typing_application (syntax_table (origin original))
   (Succ (syntax_bound (origin original))) L (R.carrier (origin original)) x))
 (ready:C.ready G s v w Z)
 (ih:derives G (M.rows false (family s v w Z) (M.Retained (seed s) O) M0 budget j))
 (rows:derives G (R.state (origin s) j T (up 15 L))) (bt:derives G (Le T (R.pool_limit (origin s))))
 (bl:derives G (Le (up 15 L) (R.pool_limit (origin s)))) (reach:derives G (Le (S0.reserve available M0 j) budget))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s)))) (st:derives G (state s v g))
 (kept:derives G (mem O s v)) (nf:derives G (normal s (arity v) (app (Var 2) (Var 3)))):
 derives G (And (result O s v g (Var 2) (pi (Var 4) (Var 5))) (result O s v g (Var 3) (Var 4))).
Proof.
 pose proof (operands_normal G s v (Var 2) (Var 3) (C.facts ready C.Started) nf) as child.
 pose proof (and_left _ _ _ (ArithmeticFusedGradedSource.child_grades G (family s v w Z) g j grade)) as lower.
 apply and_intro.
 - exact (strict G O s v w Z M0 budget j T (up 15 L) g (Var 2) (pi (Var 4) (Var 5)) ready ih rows bt bl
    (literal_function _ _ _ _ _ _ matrix) reach lower st kept (and_left _ _ _ child)).
 - exact (strict G O s v w Z M0 budget j T (up 15 L) g (Var 3) (Var 4) ready ih rows bt bl
    (ArithmeticFusedApplicationRange.literal_argument _ _ _ _ _ _ matrix) reach lower st kept (and_right _ _ _ child)).
Defined.
End Application.

Module App:=ArithmeticFusedApplicationRange.ArithmeticFusedApplicationRange.
Module Window:=ArithmeticFusedFutureWindow.ArithmeticFusedFutureWindow.
Local Abbreviation rn:=rename_term.
Local Abbreviation coords:=I.coordinates.
Local Abbreviation next_family O s v w Z e seed0 g:=(MF.Family
 (ArithmeticFusedGradedFamily.Family (S0.window (App.family s v w Z) e) seed0 g) O).
Local Abbreviation on_frame O s v seed0 g:=(ArithmeticFusedMemoryResult.result O (source s) (tick v) (local s v)
 (worlds s v) (ArithmeticFusedEnvironmentWidth.limit (bound s)) seed0 g).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in field K].
Lemma next_ren O s v w Z e seed0 g f : MF.ren f (next_family O s v w Z e seed0 g)=
 next_family (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f e) (rn f seed0) (rn f g).
Proof.
 match goal with |- _ = ?rhs => change (MF.Family (ArithmeticFusedGradedFamily.Family
 (ArithmeticFusedFutureFrameFamily.ren f (S0.window (App.family s v w Z) e)) (rn f seed0) (rn f g))
 (rename_parameters f O)=rhs) end.
 rewrite App.window_ren;reflexivity.
Qed.

Definition at_window G O s v w Z e seed0 g t A ins (ready:C.ready G s v w Z)
 (win:derives G (Window.point s v e ins)) (bi:derives G (Le ins (App.capacity s)))
 (ih:derives G (MF.spec (next_family O s v w Z e seed0 g) (arity v) (domain v) t A))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed0 g (depth v) (context v)))
 (memory:derives G (mem O s v)) (nf:derives G (normal s (arity v) t)):
 derives G (on_frame O s (Window.narrow v e ins) seed0 g t A).
Proof.
 pose (next:=Window.narrow v e ins).
 eapply (MF.use G (next_family O s v w Z e seed0 g) (coords (physical s) next) (arity v) (domain v) t A);
   [|exact ih| |exact nf].
 - intros i small;destruct (Nat.eq_dec i 15) as [->|other].
   + eapply transitive;[exact bi|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
     change (derives G (Le (coords (physical s) next i) Z)).
     replace (coords (physical s) next i) with (coords (physical s) v i).
     * exact (C.fields ready i small).
     * unfold next;destruct i as [|i];[reflexivity|];do 14 (destruct i as [|i];[reflexivity|]);lia.
 - apply and_intro.
   + apply and_intro;[|exact root].
     eapply (I.collect_concrete G s next w (App.box s Z)).
     * exact (C.clock_eq ready).
     * exact (and_right _ _ _ win).
     * exact (C.facts ready C.Retained).
     * exact (C.facts ready C.Profile).
     * exact (and_left _ _ _ win).
   + change (derives G (MF.memory (MF.Family (ArithmeticFusedGradedFamily.Family
       (I.family s (source_depth next) (target_depth next) w (remaining next) (App.box s Z)) seed0 g) O)
         (coords (physical s) next) (arity next) (domain next))).
     rewrite MF.memory_at,I.coordinates_setup,I.coordinates_frame by exact (C.clock_eq ready).
     exact memory.
Defined.

Definition selected O s v e seed0 g f T t A ins:=let next:=Window.narrow v e ins in
 And (Window.point s v e ins) (And (on_frame O s next seed0 g f T) (on_frame O s next seed0 g t A)).
Definition answer O s v e seed0 g f T t A:=exists_block 1 (App.capacity s)
 (selected (up_parameters 1 O) (move_setup Datatypes.S s) (move_frame Datatypes.S v) (up 1 e) (up 1 seed0)
   (up 1 g) (up 1 f) (up 1 T) (up 1 t) (up 1 A) (Var 0)).
Definition select_window G O s v w Z e seed0 g f T t A (ready:C.ready G s v w Z)
 (within:derives G (Le e (remaining v)))
 (function:derives G (MF.spec (next_family O s v w Z e seed0 g) (arity v) (domain v) f T))
 (argument:derives G (MF.spec (next_family O s v w Z e seed0 g) (arity v) (domain v) t A))
 (root:derives G (ArithmeticFusedGradedLookup.state (target s) seed0 g (depth v) (context v)))
 (memory:derives G (mem O s v)) (nf:derives G (normal s (arity v) (app f t))):
 derives G (answer O s v e seed0 g f T t A).
Proof.
 pose (cap:=App.capacity s).
 pose proof (C.facts ready C.Started) as started.
 assert (span:derives G (Le (Add (passed v) e) (duration s))) by
   (eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact within|field started]).
 pose proof (operands_normal G s v f t started nf) as normals.
 pose proof (push 1 cap G _ (and_left _ _ _ normals)) as nnf;unfold raise in nnf;rewrite ArithmeticFusedFutureBinderInputs.normal_ren in nnf.
 pose proof (push 1 cap G _ (and_right _ _ _ normals)) as nna;unfold raise in nna;rewrite ArithmeticFusedFutureBinderInputs.normal_ren in nna.
 pose proof (push 1 cap G _ function) as ff;unfold raise in ff;rewrite MF.spec_ren,next_ren in ff.
 pose proof (push 1 cap G _ argument) as aa;unfold raise in aa;rewrite MF.spec_ren,next_ren in aa.
 pose proof (push 1 cap G _ root) as rr;unfold raise in rr;rewrite ArithmeticFusedGradedLookup.state_ren,target_ren in rr.
 pose proof (push 1 cap G _ memory) as mm;unfold raise in mm;rewrite ArithmeticFusedFutureSourceMemory.memory_ren in mm.
 unfold answer;eapply (ArithmeticBoundedBlockMapping.map_block 1 cap);[|exact (Window.construct G s v e started span)].
 apply and_intro;[apply here|].
 match goal with |- derives ?J _ => assert (ready':C.ready J (move_setup Datatypes.S s) (move_frame Datatypes.S v)
   (up 1 w) (up 1 Z)) by (apply (C.transport G J Datatypes.S s v w Z);[intros X h;apply under;exact (push 1 cap G X h)|exact ready]) end.
 assert (bi:forall J Q, derives (Q::ArithmeticBoundedQuantifierBlocks.context 1 cap J) (Le (Var 0) (App.capacity (move_setup Datatypes.S s)))).
 { intros;rewrite <-App.capacity_ren;apply under,here. }
 apply and_intro.
 - eapply at_window;[exact ready'|apply here|apply bi|apply under;exact ff|apply under;exact rr|apply under;exact mm|apply under;exact nnf].
 - eapply at_window;[exact ready'|apply here|apply bi|apply under;exact aa|apply under;exact rr|apply under;exact mm|apply under;exact nna].
Defined.
Section WindowApplication.
Variables (G:list formula) (O:parameters) (original:setup) (k0 n0 available w Z:term) (a:nat->term).
Let s:=move_setup (fun i=>15+i) original.
Let v:=I.at_frame k0 n0 available a (Var 0) (Var 1).
Variables (j M0 T L x e p seed0 g:term).
Definition window_operands
 (matrix:derives G (ArithmeticRelativeHornActions.matrix N.typing_application (syntax_table (origin original))
   (Succ (syntax_bound (origin original))) L (R.carrier (origin original)) x))
 (ready:C.ready G s v w Z)
 (ih:derives G (M.rows false (App.family s v w Z) (M.Retained seed0 O) M0 available j))
 (rows:derives G (R.state (origin s) j T (up 15 L))) (bt:derives G (Le T (R.pool_limit (origin s))))
 (bl:derives G (Le (up 15 L) (R.pool_limit (origin s))))
 (extent:derives G (Le p (Succ M0))) (reach:derives G (Le (S0.reserve e M0 (Succ j)) available))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (st:derives G (ArithmeticFusedGradedLookup.state (target s) seed0 g (depth v) (context v)))
 (kept:derives G (mem O s v)) (nf:derives G (normal s (arity v) (app (Var 2) (Var 3)))):
 derives G (answer O s v (Add p e) seed0 g (Var 2) (pi (Var 4) (Var 5)) (Var 3) (Var 4)).
Proof.
 pose proof (and_left _ _ _ (ArithmeticFusedGradedSource.child_grades G (App.family s v w Z) g j grade)) as lower.
 eapply (select_window G O s v w Z);[exact ready| | | |exact st|exact kept|exact nf].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive;[exact (S0.debit G e M0 j p extent)|exact reach].
 - exact (M.child G (App.family s v w Z) (M.Retained seed0 O) M0 available j T (up 15 L) e p g
     (Var 0) (Var 1) (Var 2) (pi (Var 4) (Var 5)) ih rows bt bl (literal_function _ _ _ _ _ _ matrix)
     extent reach lower).
 - exact (M.child G (App.family s v w Z) (M.Retained seed0 O) M0 available j T (up 15 L) e p g
     (Var 0) (Var 1) (Var 3) (Var 4) ih rows bt bl (App.literal_argument _ _ _ _ _ _ matrix)
     extent reach lower).
Defined.
End WindowApplication.
(** The physical variable retains the original observer even when the chosen
    insertion table changes after the environment was built. *)
Definition lookup_window G O s v w Z e ins a A u V (ready:C.ready G s v w Z)
 (window:derives G (Window.point s v e ins)) (mt:derives G (conditions O))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (memory:derives G (mem O s v))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin s) (arity v) (domain v) (unary TVar a) A))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local s (Window.narrow v e ins)) (unary TVar a) A u V)):
 derives G (ArithmeticFusedMemoryLeaf.selective O s (Window.narrow v e ins) (unary TVar a) u V).
Proof.
 eapply ArithmeticFusedMemoryLeaf.variable;[exact (C.bound_eq ready)|exact (C.facts ready C.OriginModel)|exact mt|
   exact (C.facts ready C.Funding)|exact reserve|exact (and_right _ _ _ window)|exact (C.facts ready C.Retained)|
   rewrite Window.source_memory;exact memory|exact typed|exact out].
Defined.

Section ReturnedBinder.
Variables (G:list formula) (O:parameters) (s:setup) (v:frame) (w Z A T Y e ins:term) (a:nat->term).
Let child:=ArithmeticFusedFutureBinderReturn.setup s v a.
Let frame0:=ArithmeticFusedFutureBinderReturn.frame s v A T Y e ins.
Definition lookup_binder_window w' Z' e' ins' i B u V (ready:C.ready G s v w Z) (child_ready:C.ready G child frame0 w' Z')
 (next:derives G (Le (Succ (tick v)) (duration s)))
 (fresh:derives G (conditions (ArithmeticFusedFutureBinderReturn.worker s v a)))
 (replaced:derives G (ArithmeticTypedEnvironmentSyntax.replaced (physical s) (Succ Zero) (depth v) (env v) A T))
 (shifted:derives G (ArithmeticSupportedLiftResult.shifted (ArithmeticFusedFutureBinderReturn.worker s v a) (env v) Y))
 (memory:derives G (mem O s v))
 (window:derives G (Window.point child frame0 e' ins')) (mt:derives G (conditions O))
 (reserve:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (width s)))
 (typed:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin child) (arity frame0) (domain frame0) (unary TVar i) B))
 (out:derives G (ArithmeticFusedFutureComputedEntry.joined (local child (Window.narrow frame0 e' ins')) (unary TVar i) B u V)):
 derives G (ArithmeticFusedMemoryLeaf.selective O child (Window.narrow frame0 e' ins') (unary TVar i) u V).
Proof.
 eapply lookup_window;[exact child_ready|exact window|exact mt|exact reserve| |exact typed|exact out].
 exact (ArithmeticFusedFutureMemoryBinder.returned G O s v A T Y e ins a
   (C.facts ready C.OriginModel) (C.facts ready C.Started) next fresh replaced shifted memory).
Defined.
End ReturnedBinder.
End ArithmeticFusedMemoryPremise.
Print Assumptions ArithmeticFusedMemoryPremise.strict.
Print Assumptions ArithmeticFusedMemoryPremise.operands.
Print Assumptions ArithmeticFusedMemoryPremise.window_operands.
Print Assumptions ArithmeticFusedMemoryPremise.lookup_binder_window.
