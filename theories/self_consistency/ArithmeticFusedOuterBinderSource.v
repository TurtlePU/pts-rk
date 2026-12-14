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
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureBinderReadback ArithmeticFusedOuterBinderExecute ArithmeticFusedOuterBinderInputs
 ArithmeticFusedIndexedMemoryResult ArithmeticFusedIndexedMemoryFamily ArithmeticFusedMemoryFamily ArithmeticFusedGradedFamily ArithmeticFusedFramedFunding
 ArithmeticFusedFutureSourceMemory ArithmeticFusedGradedLookup ArithmeticFusedCapturedNumerics ArithmeticFusedPrepaidBudgetScale
 ArithmeticTypedFamilyInvariant ArithmeticTypingOffsetParameters.
Module ArithmeticFusedOuterBinderSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureBinderInputs.ArithmeticFusedFutureBinderInputs.
Local Abbreviation cl:=ArithmeticFusedFutureBinderReadback.classifier.
Local Abbreviation rr:=ArithmeticFusedIndexedMemoryResult.result.
Local Abbreviation rn:=rename_term.
Local Abbreviation ff:=ArithmeticFusedOuterBinderInputs.family.
Local Abbreviation ix:=ArithmeticFusedIndexedMemoryFamily.spec.
Local Abbreviation lo:=ArithmeticFusedOuterBinderInputs.input.
Local Abbreviation bb:=ArithmeticFusedFutureBinderReadback.raw.
Local Abbreviation ext:=(binary GExtend).
Definition raw O s v w Z g lam (p:nat->term) A i:=match i with
 |DomainIH=>ix (ff O s v w Z g) (arity v) (domain v) (p 0) (unary TSort (p 3))
 |RangeIH=>ix (ff O s v w Z (Succ g)) (Succ (arity v)) (ext (domain v) A) (p 1) (unary TSort (p 5))
 |BodyIH=>if lam then ix (ff O s v w Z (Succ g)) (Succ (arity v)) (ext (domain v) A) (p 2) (p 1) else Eq Zero Zero
 |_=>bb s v w Z lam p A i end.
Lemma raw_ren O s v w Z g lam p A i f:rename_formula f (raw O s v w Z g lam p A i)=
 raw (rename_parameters f O) (move_setup f s) (move_frame f v) (rn f w) (rn f Z) (rn f g) lam (pmap f p) (rn f A) i.
Proof.
 destruct i;try apply ArithmeticFusedFutureBinderReadback.raw_ren;cbn [raw];try destruct lam;try reflexivity;
 rewrite ArithmeticFusedIndexedMemoryFamily.spec_ren,ArithmeticFusedOuterBinderInputs.family_ren;
 repeat first [rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename];reflexivity.
Qed.
Definition logical O s v w Z g:=ArithmeticFusedMemoryFamily.Family (ArithmeticFusedGradedFamily.Family (family s v w Z) (ArithmeticFusedFramedFunding.seed s) g) O.
Definition equal_C G O s v w Z g k C t A C2 := ArithmeticTypedFamilyInvariant.equal_C ArithmeticFusedIndexedMemoryFamily.schema G (logical O s v w Z g) k C t A C2.
Definition aligned G O s v w Z g lam p A
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (subject lam p)))
 (eq:derives G (Eq A (p 0))) (h:forall i,derives G (raw O s v w Z g lam p A i)):
 forall i,derives G (lo O s v w Z g lam p i).
Proof.
 pose proof (ArithmeticBinaryConstructors.binary_equal G GExtend (domain v) A (domain v) (p 0) (eq_reflexivity G _) eq) as ctx.
 destruct i;try exact nf;try first [exact (h DomainType)|exact (h DomainGrade)|exact (h RangeGrade)|exact (h DomainIH)|
 exact (h FormGrade)|exact (h FormMaximum)].
 - destruct lam;[|exact (h ParentType)]. eapply ArithmeticFusedBinderAssembly.typed_classifier;
   [exact (ArithmeticBinaryConstructors.binary_equal G TPi A (p 1) (p 0) (p 1) eq (eq_reflexivity G _))|exact (h ParentType)].
 - exact (ArithmeticBinderPrefixes.second G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) _ _ _ [p 1;unary TSort (p 5)] ctx (h RangeType)).
 - exact (equal_C G O s v w Z (Succ g) _ _ _ _ _ ctx (h RangeIH)).
 - destruct lam;[|exact (h BodyType)].
   exact (ArithmeticBinderPrefixes.second G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) _ _ _ [p 2;p 1] ctx (h BodyType)).
 - destruct lam;[|exact (h BodyIH)]. exact (equal_C G O s v w Z (Succ g) _ _ _ _ _ ctx (h BodyIH)).
Defined.
Definition changed G O P tick L W b seed g t A B (eq:derives G (Eq A B)) (r:derives G (rr O P tick L W b seed g t A)):
 derives G (rr O P tick L W b seed g t B).
Proof.
 pose proof (eq_subst G A B (rr (rename_parameters Datatypes.S O) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)
 (shift_term tick) (ArithmeticFusedFutureWorldEnvironment.ren Datatypes.S L) (ArithmeticFusedFutureGuardedWorld.ren Datatypes.S W)
 (shift_term b) (shift_term seed) (shift_term g) (shift_term t) (Var 0))) as mv.
 unfold inst in mv;rewrite !ArithmeticFusedIndexedMemoryResult.result_sub,!parameters_inst,!ArithmeticTypingOffsetParameters.parameters_inst,
 !ArithmeticFusedFutureBinderReadback.world_inst,!ArithmeticFusedFutureBinderReadback.guard_inst,!instantiate_shift_term in mv.
 exact (mv eq r).
Defined.
Definition within G O s v w Z g lam p A d (M:ready G s v w Z)
 (bo:derives G (Le (normal_bound O) (ArithmeticFusedCapturedNumerics.carrier s)))
 (bg:derives G (Le g (ArithmeticFusedCapturedNumerics.carrier s)))
 (grade:derives G (ArithmeticFusedGradedLookup.state (target s) (ArithmeticFusedFramedFunding.seed s) (ArithmeticFusedPrepaidBudgetScale.absolute O g) (depth v) (ArithmeticFusedFutureFrameEntries.context v)))
 (mem:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (subject lam p)))
 (r:derives G (ArithmeticFusedFutureBinderReadback.read s v p A d)) (h:forall i,derives G (raw O s v w Z g lam p A i)):
 derives G (ArithmeticFusedOuterBinderInputs.result O s v g (subject lam p) (cl lam p A)).
Proof.
 pose proof (ArithmeticFusedFutureBinderReadback.annotation G s v w Z lam p A d M nf r) as eq.
 pose (c:=ArithmeticFusedOuterBinderInputs.Scene G O s v w Z g lam p M bo bg grade mem (aligned G O s v w Z g lam p A nf eq h)).
 eapply changed;[|exact (ArithmeticFusedOuterBinderExecute.execute G O s v w Z g lam p c)].
 destruct lam;[apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact eq|apply eq_reflexivity]|apply eq_reflexivity].
Defined.
End ArithmeticFusedOuterBinderSource.
Print Assumptions ArithmeticFusedOuterBinderSource.within.
