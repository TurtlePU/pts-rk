(** The literal normalized rules use a readback annotation. Identify it
    with the normal source annotation inside the fixed source reserve,
    then execute the actual physical binder case and restore the classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticNormalReadIdentity ArithmeticBinderPrefixes ArithmeticFusedBinderAssembly ArithmeticFusedFutureSourceNormality
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyInvariant ArithmeticFusedFutureFamilyActions
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedResult ArithmeticFusedFutureGuardedFrame
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureBinderExecution.
Module ArithmeticFusedFutureBinderReadback.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureBinderInputs.ArithmeticFusedFutureBinderInputs.
Definition classifier (lam:bool) (p:nat->term) A:=if lam then binary TPi A (p 1) else unary TSort (p 7).
Definition read s v (p:nat->term) A d:=ArithmeticNormalizedFacts.fact (normal_table (origin s)) (Succ (normal_bound (origin s)))
 ArithmeticNormalizedProgram.ReadN [arity v;p 0;d;A].
Definition raw s v w Z lam (p:nat->term) A i:=match i with
 |ParentType=>typing (origin s) (arity v) (domain v) (subject lam p) (classifier lam p A)
 |ParentNormal=>Eq Zero Zero
 |RangeType=>typing (origin s) (Succ (arity v)) (binary GExtend (domain v) A) (p 1) (unary TSort (p 5))
 |RangeIH=>ArithmeticFusedFutureFrameFamily.spec (family s v w Z) (Succ (arity v)) (binary GExtend (domain v) A) (p 1) (unary TSort (p 5))
 |BodyType=>if lam then typing (origin s) (Succ (arity v)) (binary GExtend (domain v) A) (p 2) (p 1) else Eq Zero Zero
 |BodyIH=>if lam then ArithmeticFusedFutureFrameFamily.spec (family s v w Z) (Succ (arity v)) (binary GExtend (domain v) A) (p 2) (p 1) else Eq Zero Zero
 |_=>input s v w Z lam p i end.
Lemma classifier_ren lam p A f:rename_term f (classifier lam p A)=classifier lam (pmap f p) (rename_term f A).
Proof. destruct lam;[apply ArithmeticBinaryConstructors.binary_rename|apply ArithmeticArgumentPruning.unary_rename]. Qed.
Lemma read_ren s v p A d f:rename_formula f (read s v p A d)=read (move_setup f s) (move_frame f v) (pmap f p) (rename_term f A) (rename_term f d).
Proof. apply ArithmeticNormalizedFacts.fact_rename. Qed.
Lemma raw_ren s v w Z lam p A i f:rename_formula f (raw s v w Z lam p A i)=
 raw (move_setup f s) (move_frame f v) (rename_term f w) (rename_term f Z) lam (pmap f p) (rename_term f A) i.
Proof.
 destruct i;cbn [raw];try apply input_ren;try reflexivity;try destruct lam;cbn [raw];
 repeat first [rewrite typing_rename|rewrite ArithmeticFusedFutureFamilyActions.spec_ren|
 rewrite subject_ren|rewrite classifier_ren|rewrite family_ren|
 rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename];reflexivity.
Qed.
Definition annotation G s v w Z lam p A d (M:ready G s v w Z)
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (subject lam p)))
 (r:derives G (read s v p A d)):derives G (Eq A (p 0)).
Proof.
 apply symmetry.
 exact (ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ (arity v) (p 0) d A
  (and_right _ _ _ (ArithmeticFusedFutureSourceNormality.models G s v (facts M Started)))
  (and_left _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v lam _ _ _ (facts M Started) nf))
  (ArithmeticFusedFutureSourceNormality.original G s v _ _ (facts M OriginModel) (facts M Started) r)).
Defined.
Definition aligned G s v w Z lam p A
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (subject lam p)))
 (eq:derives G (Eq A (p 0))) (h:forall i,derives G (raw s v w Z lam p A i)):
 forall i,derives G (input s v w Z lam p i).
Proof.
 pose proof (ArithmeticBinaryConstructors.binary_equal G GExtend (domain v) A (domain v) (p 0) (eq_reflexivity G _) eq) as ctx.
 destruct i;try exact nf;try first [exact (h DomainType)|exact (h DomainGrade)|exact (h RangeGrade)|exact (h DomainIH)|
 exact (h FormGrade)|exact (h FormMaximum)].
 - destruct lam;[|exact (h ParentType)]. eapply ArithmeticFusedBinderAssembly.typed_classifier;
   [exact (ArithmeticBinaryConstructors.binary_equal G TPi A (p 1) (p 0) (p 1) eq (eq_reflexivity G _))|exact (h ParentType)].
 - exact (ArithmeticBinderPrefixes.second G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) _ _ _ [p 1;unary TSort (p 5)] ctx (h RangeType)).
 - eapply ArithmeticFusedFutureFamilyInvariant.equal_C;[exact ctx|exact (h RangeIH)].
 - destruct lam;[|exact (h BodyType)].
   exact (ArithmeticBinderPrefixes.second G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) _ _ _ [p 2;p 1] ctx (h BodyType)).
 - destruct lam;[|exact (h BodyIH)]. eapply ArithmeticFusedFutureFamilyInvariant.equal_C;[exact ctx|exact (h BodyIH)].
Defined.
Lemma world_inst P t:ArithmeticFusedFutureWorldEnvironment.sub (replace_zero t) (ArithmeticFusedFutureWorldEnvironment.ren Datatypes.S P)=P.
Proof.
 unfold ArithmeticFusedFutureWorldEnvironment.sub,ArithmeticFusedFutureWorldEnvironment.ren.
 rewrite ArithmeticFusedFutureWorldEnvironment.action_compose.
 rewrite <-(ArithmeticFusedFutureWorldEnvironment.identity P) at 2.
 apply ArithmeticFusedFutureWorldEnvironment.action_ext;intro x;apply instantiate_shift_term.
Qed.
Lemma guard_inst P t:ArithmeticFusedFutureGuardedWorld.sub (replace_zero t) (ArithmeticFusedFutureGuardedWorld.ren Datatypes.S P)=P.
Proof. apply ArithmeticFusedFutureGuardedFrame.parameters_inst. Qed.
Definition changed_classifier G P Q B t A A0 (eq:derives G (Eq A A0))
 (r:derives G (ArithmeticFusedFutureGuardedResult.result P Q B t A)):
 derives G (ArithmeticFusedFutureGuardedResult.result P Q B t A0).
Proof.
 pose proof (eq_subst G A A0 (ArithmeticFusedFutureGuardedResult.result
  (ArithmeticFusedFutureWorldEnvironment.ren Datatypes.S P) (ArithmeticFusedFutureGuardedWorld.ren Datatypes.S Q)
  (shift_term B) (shift_term t) (Var 0))) as step.
 unfold inst in step;rewrite !ArithmeticFusedFutureGuardedResult.result_sub,!world_inst,!guard_inst,!instantiate_shift_term in step.
 exact (step eq r).
Defined.
Definition within G s v w Z lam p A d (M:ready G s v w Z)
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (subject lam p)))
 (r:derives G (read s v p A d)) (h:forall i,derives G (raw s v w Z lam p A i)):
 derives G (ArithmeticFusedFutureBinderExecution.result s v (subject lam p) (classifier lam p A)).
Proof.
 pose proof (annotation G s v w Z lam p A d M nf r) as eq.
 pose (I:=Context G s v w Z lam p M (aligned G s v w Z lam p A nf eq h)).
 eapply changed_classifier;[|exact (ArithmeticFusedFutureBinderExecution.execute G s v w Z lam p I)].
 destruct lam;[apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact eq|apply eq_reflexivity]|apply eq_reflexivity].
Defined.
End ArithmeticFusedFutureBinderReadback.
Print Assumptions ArithmeticFusedFutureBinderReadback.within.
