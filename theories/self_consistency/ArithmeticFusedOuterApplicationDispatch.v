(** Choose the full prepaid physical horizon and distinguish the two actual
    computed heads. Both continuations return to the original caller. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticScopedRenaming ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedFutureBinderExecution ArithmeticFusedFutureFamilyInstance ArithmeticFusedApplicationRange ArithmeticFusedPrepaidBudgetScale
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedOuterBinderInputs ArithmeticFusedOuterApplicationChildren ArithmeticFusedOuterApplicationSelection
 ArithmeticFusedOuterApplicationFamily ArithmeticFusedOuterApplicationNamed ArithmeticFusedOuterApplicationWindow.
Module ArithmeticFusedOuterApplicationDispatch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticFusedOuterApplicationSelection.ArithmeticFusedOuterApplicationSelection ArithmeticFusedOuterApplicationNamed.ArithmeticFusedOuterApplicationNamed.
Local Abbreviation rn:=rename_term. Local Abbreviation pm:=ArithmeticFusedOuterApplicationChildren.map.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation stride:=ArithmeticFusedPrepaidBudgetScale.stride.
Local Abbreviation move0:=ArithmeticFusedZeroFrameWitnesses.move.
Definition result X:=ArithmeticFusedOuterBinderInputs.result (observer X) (physical X) (caller X) (grade X)
 (app (assignment X 2) (assignment X 3)) (assignment X 6).
Definition paid X:=Le (Add (stride (observer X)) (remaining (caller X))) (horizon X).
Definition goal X:=Imp (paid X) (result X).
Lemma result_ren X f:rename_formula f (result X)=result (move f X).
Proof. unfold result;rewrite ArithmeticFusedOuterBinderInputs.result_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma goal_ren X f:rename_formula f (goal X)=goal (move f X).
Proof. unfold goal;cbn [rename_formula];rewrite result_ren;reflexivity. Qed.
Definition retain G J f X u V q H B VB (mv:move0 G J f) (b:named G X u V q H B VB):
 named J (move f X) (pm f u) (pm f V) (pm f q) (rn f H) (rn f B) (rn f VB).
Proof.
 constructor;[exact (keep _ _ _ _ _ _ _ _ mv (chosen b))| | |].
 - pose proof (mv _ (small b)) as h;cbn [rename_formula] in h;rewrite bound_ren in h;exact h.
 - pose proof (mv _ (small_type b)) as h;cbn [rename_formula] in h;rewrite bound_ren in h;exact h.
 - pose proof (mv _ (range0 b)) as h;unfold range_point in h;rewrite ArithmeticFusedOuterBinderInputs.point_ren,
   ArithmeticFusedFutureBinderExecution.child_ren,ArithmeticFusedFutureBinderExecution.after_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
Defined.
Definition neutral:=forall G X u V q H B VB,named G X u V q H B VB->derives G (paid X)->derives G (Not (lambda (u 1)))->derives G (result X).
Definition contracted:=forall G X u V q H B VB ann h,named G X u V q H B VB->derives G (paid X)->derives G (Eq (u 1) (lam ann h))->derives G (result X).
Section Heads.
Variables (at_neutral:neutral) (at_lambda:contracted).
Definition split G X u V q H B VB (b:named G X u V q H B VB):derives G (goal X).
Proof.
 apply imp_intro. eapply or_elim;[apply (classical _ (lambda (u 1)))| |].
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 (u 1));[|apply here].
   unfold raise. rewrite result_ren.
   match goal with |-derives ?J _=>assert (mv:move0 G J (fun i=>2+i))
    by (intros A d;apply under;apply push;do 2 apply under;exact d) end.
   eapply (at_lambda _ _ _ _ _ _ _ _ (Var 1) (Var 0));[exact (retain _ _ _ _ _ _ _ _ _ _ mv b)| |apply here].
   match goal with |-derives ?J0 _=>change (derives J0 (raise 2 (paid X))) end;apply under,push,under,here.
 - pose (f:=fun i:nat=>i).
   match goal with |-derives ?J _=>assert (mv:move0 G J f)
    by (intros A d;unfold f;rewrite ArithmeticScopedRenaming.identity;do 2 apply under;exact d) end.
   rewrite <-(ArithmeticScopedRenaming.identity (result X)),result_ren.
   eapply at_neutral;[exact (retain _ _ _ _ _ _ _ _ _ _ mv b)| |].
   + match goal with |-derives ?J0 _=>change (derives J0 (rename_formula f (paid X))) end;unfold f;rewrite ArithmeticScopedRenaming.identity;apply under,here.
   + match goal with |-derives ?J0 _=>change (derives J0 (Not (lambda (rn f (u 1))))) end;rewrite <-lambda_rename.
     match goal with |-derives ?J0 _=>change (derives J0 (rename_formula f (Not (lambda (u 1))))) end;unfold f;rewrite ArithmeticScopedRenaming.identity;apply here.
Defined.
Definition physical:ArithmeticFusedOuterApplicationFamily.physical.
Proof.
 intros G O s v w cash0 Z M j T L g p a.
 pose (e:=Add (stride O) (remaining v)).
 pose (original:=Request O s v w cash0 Z M j T L g p e Zero).
 pose (win:=ArithmeticFusedOuterApplicationWindow.choose _ _ _ _ _ _ _ _ _ _ _ _ _ a e (reflexive G e)).
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 (ArithmeticFusedApplicationRange.capacity s));[|exact win].
 unfold raise. match goal with |-derives ?J0 _=>change (derives J0 (rename_formula (fun i=>1+i) (result original))) end. rewrite result_ren.
 pose (f:=fun i:nat=>1+i). pose (x:=move f original).
 pose (y:=Request (observer x) (physical x) (caller x) (width0 x) (cash x) (box x) (debit x) (row x) (previous x) (last x)
   (grade x) (assignment x) (horizon x) (Var 0)).
 match goal with |-derives ?J0 _=>change (derives J0 (result y)) end.
 match goal with |-derives (?F0 :: ?J) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 1 (ArithmeticFusedApplicationRange.capacity s) G F0) end.
 pose (s' := ArithmeticFusedOuterApplicationFamily.carry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv a).
 eapply imp_elim;[apply (all goal goal_ren split _ y)|apply reflexive].
 constructor;[exact s'|apply reflexive|].
 eapply (ArithmeticFusedOuterApplicationWindow.at_window _ _ _ _ _ _ _ _ _ _ _ _ _ s');[apply reflexive| |apply here].
 unfold y,x,f;cbn [insertion0];rewrite <-ArithmeticFusedApplicationRange.capacity_ren.
 apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
Defined.
End Heads.
End ArithmeticFusedOuterApplicationDispatch.
Print Assumptions ArithmeticFusedOuterApplicationDispatch.physical.
