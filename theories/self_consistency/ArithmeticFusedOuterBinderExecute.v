(** Execute the earlier rows and binder allocation, keeping all named
    returns on one physical environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureBinderExecution ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureFamilyContext ArithmeticFusedEnvironmentWidth ArithmeticFusedOuterBinderInputs ArithmeticFusedOuterBinderStage
 ArithmeticFusedOuterBinderParent.
Module ArithmeticFusedOuterBinderExecute.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureBinderInputs.ArithmeticFusedFutureBinderInputs.
Local Abbreviation scene:=ArithmeticFusedOuterBinderInputs.scene. Local Abbreviation goal:=ArithmeticFusedOuterBinderInputs.goal.
Local Abbreviation point:=ArithmeticFusedOuterBinderInputs.point. Local Abbreviation open0:=ArithmeticFusedOuterBinderInputs.open_result.
Local Abbreviation run:=ArithmeticFusedOuterBinderStage.query. Local Abbreviation save:=ArithmeticFusedOuterBinderStage.carry.
Local Abbreviation src:=ArithmeticFusedOuterBinderInputs.source. Local Abbreviation role:=ArithmeticFusedOuterBinderStage.chosen.
Local Abbreviation cx0:=ArithmeticFusedOuterBinderStage.input0. Local Abbreviation sort:=(unary TSort).
Local Abbreviation child:=ArithmeticFusedFutureBinderExecution.child. Local Abbreviation step:=ArithmeticFusedFutureBinderExecution.after.
Local Abbreviation limit s:=(ArithmeticFusedEnvironmentWidth.limit (bound s)). Local Abbreviation rn:=rename_term.
Lemma child_ren O s v g p Y H0 q t A u V f:
 rename_formula f (point O (child s v q) (step s v (p 0) Y H0) (Succ g) t A u V)=
 point (rename_parameters f O) (child (move_setup f s) (move_frame f v) (pmap f q))
 (step (move_setup f s) (move_frame f v) (pmap f p 0) (rn f Y) (rn f H0)) (Succ (rn f g))
 (rn f t) (rn f A) (rn f u) (rn f V).
Proof. rewrite ArithmeticFusedOuterBinderInputs.point_ren,ArithmeticFusedFutureBinderExecution.child_ren,
 ArithmeticFusedFutureBinderExecution.after_ren;reflexivity. Qed.
Definition range G O s v w Z g lam p Y V q H0 (M:role G O s v w Z g lam p Y V q H0) B Vb
 (bz:derives G (Le B (limit s)))
 (cod:derives G (point O (child s v q) (step s v (p 0) Y H0) (Succ g) (p 1) (sort (p 5)) B Vb)):derives G (goal O s v g lam p).
Proof.
 destruct lam.
 - pose (c:=cx0 M). pose (r:=ArithmeticFusedOuterBinderInputs.ready c).
   pose proof (ArithmeticFusedFutureFamilyBinder.children G s v true _ _ _
     (ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.Started) (src c ParentNormal)) as nf.
   pose proof (run _ _ _ _ _ _ _ _ _ _ _ _ _ M (p 2) (p 1) (src c BodyType) (src c BodyIH) (and_right _ _ _ nf)) as ans.
   eapply open0;[exact ans|]. intros J f mv u Vu bu bvu raw. rewrite ArithmeticFusedOuterBinderInputs.goal_ren.
   pose proof (mv _ bz) as b';cbn [rename_formula] in b';rewrite ArithmeticFusedEnvironmentWidth.limit_ren in b'.
   pose proof (mv _ cod) as co;rewrite child_ren,ArithmeticArgumentPruning.unary_rename in co.
   rewrite ArithmeticFusedFutureBinderExecution.child_ren,ArithmeticFusedFutureBinderExecution.after_ren in raw.
   exact (ArithmeticFusedOuterBinderParent.abstraction J (rename_parameters f O) (move_setup f s) (move_frame f v)
    (rn f w) (rn f Z) (rn f g) (pmap f p) (rn f Y) (rn f V) (pmap f q) (rn f H0) (rn f B) (rn f Vb)
    co b' (save _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv M) u Vu bu raw).
 - exact (ArithmeticFusedOuterBinderParent.product G O s v w Z g p Y V q H0 B Vb cod bz M).
Defined.
Definition binder G O s v w Z g lam p Y V q H0 (M:role G O s v w Z g lam p Y V q H0):derives G (goal O s v g lam p).
Proof.
 pose (c:=cx0 M).
 pose proof (run _ _ _ _ _ _ _ _ _ _ _ _ _ M (p 1) (sort (p 5)) (src c RangeType) (src c RangeIH)
    (ArithmeticFusedOuterBinderStage.range_nf _ _ _ _ _ _ _ _ _ c)) as cod.
 eapply open0;[exact cod|]. intros J f mv B Vb bz bv raw.
 rewrite ArithmeticFusedOuterBinderInputs.goal_ren.
 rewrite ArithmeticFusedFutureBinderExecution.child_ren,ArithmeticFusedFutureBinderExecution.after_ren,ArithmeticArgumentPruning.unary_rename in raw.
 exact (range J (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f g) lam (pmap f p)
 (rn f Y) (rn f V) (pmap f q) (rn f H0) (save _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv M) B Vb bz raw).
Defined.
Definition enter G O s v w Z g lam p (c:scene G O s v w Z g lam p) Y V (by0:derives G (Le Y (limit s)))
 (d:derives G (point O s v g (p 0) (sort (p 3)) Y V)):derives G (goal O s v g lam p).
Proof.
 eapply (ArithmeticFusedFutureTypedBinder.open_step_for true);[exact (ArithmeticFusedOuterBinderStage.allocation _ _ _ _ _ _ _ _ _ c Y V d)|].
 intros J f mv q H0 bt bh fresh joint sh;rewrite ArithmeticFusedOuterBinderInputs.goal_ren.
 eapply binder;constructor.
 - exact (ArithmeticFusedOuterBinderInputs.carry _ _ _ _ _ _ _ _ _ _ _ mv c).
 - exact fresh.
 - exact joint.
 - exact sh.
 - intros i hi;pose proof (bt i hi) as b;rewrite ArithmeticFusedFutureFamilyContext.reserve_ren in b;exact b.
 - pose proof (mv _ by0) as b;cbn [rename_formula] in b;rewrite ArithmeticFusedEnvironmentWidth.limit_ren in b;exact b.
 - pose proof (mv _ d) as r;rewrite ArithmeticFusedOuterBinderInputs.point_ren,ArithmeticArgumentPruning.unary_rename in r;exact r.
Defined.
Definition execute G O s v w Z g lam p (c:scene G O s v w Z g lam p):derives G (goal O s v g lam p).
Proof.
 eapply open0;[exact (ArithmeticFusedOuterBinderStage.domain_result _ _ _ _ _ _ _ _ _ c)|].
 intros J f mv Y V by0 bv r;rewrite ArithmeticFusedOuterBinderInputs.goal_ren;rewrite ArithmeticArgumentPruning.unary_rename in r.
 exact (enter J (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f g) lam (pmap f p)
 (ArithmeticFusedOuterBinderInputs.carry _ _ _ _ _ _ _ _ _ _ _ mv c) Y V by0 r).
Defined.
End ArithmeticFusedOuterBinderExecute.
Print Assumptions ArithmeticFusedOuterBinderExecute.execute.
