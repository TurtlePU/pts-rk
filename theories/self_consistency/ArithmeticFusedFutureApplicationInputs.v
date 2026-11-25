(** The five actual typing children of the literal application rule. Normal
    subjects are recovered in the fixed source reserve, never by assuming a
    fresh typing of the product or a recursive provider for arbitrary terms. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticAtomicNormalPromotion
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureBinderInputs ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFamilyActions
 ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureSourceNormality.
Module ArithmeticFusedFutureApplicationInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation family:=ArithmeticFusedFutureBinderInputs.family.
Local Abbreviation pmap:=ArithmeticFusedFutureBinderInputs.pmap.
Local Abbreviation normal:=ArithmeticFusedFutureFamilyBinder.normal.
(** Parameters: domain, range, function, argument, result classifier,
    domain grade/value, range grade/value. *)
Inductive child:=Domain|Range|Function|Argument|Classifier.
Definition subject (p:nat->term) i:=p (match i with Domain=>0|Range=>1|Function=>2|Argument=>3|Classifier=>4 end).
Definition annotation (p:nat->term) i:=match i with
 |Domain=>unary TSort (p 5)|Range|Classifier=>unary TSort (p 7)
 |Function=>binary TPi (p 0) (p 1)|Argument=>p 0 end.
Definition depth v i:=match i with Range=>Succ (arity v)|_=>arity v end.
Definition ctx v (p:nat->term) i:=match i with Range=>binary GExtend (domain v) (p 0)|_=>domain v end.
Inductive premise:=Typed (i:child)|IH (i:child)|ParentNormal|ClassifierNormal|DomainGrade|RangeGrade.
Definition input s v w Z (p:nat->term) i:=match i with
 |Typed c=>typing (origin s) (depth v c) (ctx v p c) (subject p c) (annotation p c)
 |IH c=>ArithmeticFusedFutureFrameFamily.spec (family s v w Z) (depth v c) (ctx v p c) (subject p c) (annotation p c)
 |ParentNormal=>normal s (arity v) (binary TApp (p 2) (p 3))
 |ClassifierNormal=>ArithmeticNormalizedFacts.fact (normal_table (origin s)) (Succ (normal_bound (origin s))) ArithmeticNormalizedProgram.Normal [arity v;p 4]
 |DomainGrade=>fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [p 5;p 6]
 |RangeGrade=>fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [p 7;p 8]
 end.
Record context G s v w Z p:=Context {
 frame:ArithmeticFusedFutureFamilyContext.ready G s v w Z;
 source:forall i,derives G (input s v w Z p i) }.
Arguments frame {G s v w Z p} _.
Arguments source {G s v w Z p} _ _.
Lemma subject_ren p i f:rename_term f (subject p i)=subject (pmap f p) i.
Proof. destruct i;reflexivity. Qed.
Lemma annotation_ren p i f:rename_term f (annotation p i)=annotation (pmap f p) i.
Proof. destruct i;cbn [annotation];first [apply ArithmeticArgumentPruning.unary_rename|apply ArithmeticBinaryConstructors.binary_rename|reflexivity]. Qed.
Lemma depth_ren v i f:rename_term f (depth v i)=depth (move_frame f v) i.
Proof. destruct i;reflexivity. Qed.
Lemma ctx_ren v p i f:rename_term f (ctx v p i)=ctx (move_frame f v) (pmap f p) i.
Proof. destruct i;first [apply ArithmeticBinaryConstructors.binary_rename|reflexivity]. Qed.
Lemma input_ren s v w Z p i f:rename_formula f (input s v w Z p i)=
 input (move_setup f s) (move_frame f v) (rename_term f w) (rename_term f Z) (pmap f p) i.
Proof.
 destruct i;cbn [input];repeat first [rewrite typing_rename|rewrite ArithmeticFusedFutureBinderInputs.normal_ren|
 rewrite ArithmeticFusedFutureFamilyActions.spec_ren|rewrite ArithmeticFusedFutureBinderInputs.family_ren|
 rewrite ArithmeticNormalizedFacts.fact_rename|rewrite fact_rename|rewrite subject_ren|rewrite annotation_ren|
 rewrite depth_ren|rewrite ctx_ren|rewrite ArithmeticBinaryConstructors.binary_rename];reflexivity.
Qed.
Definition transport G J f s v w Z p (move:forall X,derives G X->derives J (rename_formula f X))
 (M:context G s v w Z p):context J (move_setup f s) (move_frame f v) (rename_term f w) (rename_term f Z) (pmap f p).
Proof. constructor;[exact (ArithmeticFusedFutureFamilyContext.transport G J f s v w Z move (frame M))|].
 intro i;rewrite <-input_ren;apply move,source,M. Defined.
Definition operands G s v w Z p (M:context G s v w Z p):
 derives G (And (normal s (arity v) (p 2)) (normal s (arity v) (p 3))).
Proof.
 pose proof (and_right _ _ _ (ArithmeticFusedFutureSourceNormality.models G s v
  (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.Started))) as model.
 pose proof (ArithmeticNormalAtomicView.normal_atomic G TApp _ _ _ _ _ (arity v) _ ltac:(discriminate) model (source M ParentNormal)) as atomic.
 pose proof (ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ (arity v) (p 2) (p 3) model atomic) as children.
 apply and_intro;[eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact model|exact (and_left _ _ _ children)]|exact (and_right _ _ _ children)].
Defined.
Definition product_normal G s v w Z p (M:context G s v w Z p):
 derives G (And (normal s (arity v) (p 0)) (normal s (Succ (arity v)) (p 1))).
Proof.
 pose proof (ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _
  (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.OriginModel)
  (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.Started) (source M (Typed Function))) as nf.
 exact (ArithmeticFusedFutureFamilyBinder.children G s v false _ _ _
  (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.Started) nf).
Defined.
Definition child_normal G s v w Z p i (M:context G s v w Z p):derives G (normal s (depth v i) (subject p i)).
Proof.
 destruct i.
 - exact (and_left _ _ _ (product_normal G s v w Z p M)).
 - exact (and_right _ _ _ (product_normal G s v w Z p M)).
 - exact (and_left _ _ _ (operands G s v w Z p M)).
 - exact (and_right _ _ _ (operands G s v w Z p M)).
 - exact (ArithmeticFusedFutureSourceNormality.original G s v _ _
    (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.OriginModel)
    (ArithmeticFusedFutureFamilyContext.facts (frame M) ArithmeticFusedFutureFamilyContext.Started) (source M ClassifierNormal)).
Defined.
End ArithmeticFusedFutureApplicationInputs.
Print Assumptions ArithmeticFusedFutureApplicationInputs.child_normal.
