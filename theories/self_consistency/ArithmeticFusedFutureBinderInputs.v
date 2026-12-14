(** The actual original product/lambda premises and their corresponding
    family IHs, transported together when bounded witnesses are opened. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilyActions
 ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureSourceNormality.
Module ArithmeticFusedFutureBinderInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Definition family s v w Z:=ArithmeticFusedFutureFamilyInstance.family s (source_depth v) (target_depth v) w (remaining v) Z.
Definition pmap f (p:nat->term):=fun i=>rename_term f (p i).
Definition subject (lam:bool) (p:nat->term):=binary (if lam then TLam else TPi) (p 0) (if lam then p 2 else p 1).
Definition classifier (lam:bool) (p:nat->term):=if lam then binary TPi (p 0) (p 1) else unary TSort (p 7).
Definition child_ctx v (p:nat->term):=binary GExtend (domain v) (p 0).
Inductive premise:=ParentType|ParentNormal|DomainType|DomainGrade|RangeType|RangeGrade|DomainIH|RangeIH|BodyType|BodyIH|FormGrade|FormMaximum.
Definition input s v w Z lam (p:nat->term) i:=match i with
 |ParentType=>typing (origin s) (arity v) (domain v) (subject lam p) (classifier lam p)
 |ParentNormal=>ArithmeticFusedFutureFamilyBinder.normal s (arity v) (subject lam p)
 |DomainType=>typing (origin s) (arity v) (domain v) (p 0) (unary TSort (p 3))
 |DomainGrade=>fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [p 3;p 4]
 |RangeType=>typing (origin s) (Succ (arity v)) (child_ctx v p) (p 1) (unary TSort (p 5))
 |RangeGrade=>fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [p 5;p 6]
 |DomainIH=>ArithmeticFusedFutureFrameFamily.spec (family s v w Z) (arity v) (domain v) (p 0) (unary TSort (p 3))
 |RangeIH=>ArithmeticFusedFutureFrameFamily.spec (family s v w Z) (Succ (arity v)) (child_ctx v p) (p 1) (unary TSort (p 5))
 |BodyType=>if lam then typing (origin s) (Succ (arity v)) (child_ctx v p) (p 2) (p 1) else Eq Zero Zero
 |BodyIH=>if lam then ArithmeticFusedFutureFrameFamily.spec (family s v w Z) (Succ (arity v)) (child_ctx v p) (p 2) (p 1) else Eq Zero Zero
 |FormGrade=>if lam then Eq Zero Zero else fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [p 7;p 8]
 |FormMaximum=>if lam then Eq Zero Zero else fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Maximum [Succ (p 4);p 6;p 8]
 end.
Record context G s v w Z lam p:=Context {
 frame:ArithmeticFusedFutureFamilyContext.ready G s v w Z;
 source:forall i,derives G (input s v w Z lam p i) }.
Arguments frame {G s v w Z lam p} _.
Arguments source {G s v w Z lam p} _ _.
Lemma family_ren s v w Z f:ArithmeticFusedFutureFrameFamily.ren f (family s v w Z)=
 family (move_setup f s) (move_frame f v) (rename_term f w) (rename_term f Z).
Proof. apply ArithmeticFusedFutureFamilyInstance.family_ren. Qed.
Lemma subject_ren lam p f:rename_term f (subject lam p)=subject lam (pmap f p).
Proof. destruct lam;apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma classifier_ren lam p f:rename_term f (classifier lam p)=classifier lam (pmap f p).
Proof. destruct lam;[apply ArithmeticBinaryConstructors.binary_rename|apply ArithmeticArgumentPruning.unary_rename]. Qed.
Lemma child_ctx_ren v p f:rename_term f (child_ctx v p)=child_ctx (move_frame f v) (pmap f p).
Proof. apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma normal_ren s k t f:rename_formula f (ArithmeticFusedFutureFamilyBinder.normal s k t)=
 ArithmeticFusedFutureFamilyBinder.normal (move_setup f s) (rename_term f k) (rename_term f t).
Proof. unfold ArithmeticFusedFutureFamilyBinder.normal;rewrite ArithmeticNormalizedFacts.fact_rename;
 cbn [rename_term map];rewrite ArithmeticFusedFutureBinderChoice.source_ren;reflexivity. Qed.
Lemma input_ren s v w Z lam p i f:rename_formula f (input s v w Z lam p i)=
 input (move_setup f s) (move_frame f v) (rename_term f w) (rename_term f Z) lam (pmap f p) i.
Proof.
 destruct i;cbn [input];try destruct lam;cbn [input];
 repeat first [rewrite typing_rename|rewrite normal_ren|rewrite ArithmeticFusedFutureFamilyActions.spec_ren|
 rewrite fact_rename|rewrite subject_ren|rewrite classifier_ren|rewrite child_ctx_ren|rewrite family_ren|
 rewrite ArithmeticArgumentPruning.unary_rename];reflexivity.
Qed.
Definition transport G J f s v w Z lam p (move:forall X,derives G X->derives J (rename_formula f X))
 (M:context G s v w Z lam p):context J (move_setup f s) (move_frame f v) (rename_term f w) (rename_term f Z) lam (pmap f p).
Proof. constructor;[exact (ArithmeticFusedFutureFamilyContext.transport G J f s v w Z move (frame M))|].
 intro i;rewrite <-input_ren;apply move,source,M. Defined.
Definition domain_normal G s v w Z lam p (M:context G s v w Z lam p):
 derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (p 0)).
Proof. exact (and_left _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v lam _ _ _
 (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.Started) (source M ParentNormal))). Defined.
Definition range_normal G s v w Z lam p (M:context G s v w Z lam p):
 derives G (ArithmeticFusedFutureFamilyBinder.normal s (Succ (arity v)) (p 1)).
Proof.
 destruct lam.
 - pose proof (ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _
    (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.OriginModel)
    (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.Started) (source M ParentType)) as nf.
   exact (and_right _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v false _ _ _
    (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.Started) nf)).
 - exact (and_right _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v false _ _ _
    (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.Started) (source M ParentNormal))).
Defined.
Definition body_normal G s v w Z p (M:context G s v w Z true p):
 derives G (ArithmeticFusedFutureFamilyBinder.normal s (Succ (arity v)) (p 2)).
Proof. exact (and_right _ _ _ (ArithmeticFusedFutureFamilyBinder.children G s v true _ _ _
 (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.Started) (source M ParentNormal))). Defined.
End ArithmeticFusedFutureBinderInputs.
Print Assumptions ArithmeticFusedFutureBinderInputs.range_normal.
