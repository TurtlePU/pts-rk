(** Select the strict application window in the same bounded box, and read
    the four same-context typings at their successor grade in that window. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFamilySetup
 ArithmeticFusedFutureFamilyBinder ArithmeticFusedFutureSourceNormality ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureWindow
 ArithmeticFusedFutureApplicationInputs ArithmeticFusedSourceRange ArithmeticFusedOuterWindow ArithmeticFusedOuterEarlier
 ArithmeticFusedPrepaidBudgetScale ArithmeticFusedPrepaidBudget ArithmeticFusedFramedFunding
 ArithmeticFusedGradedLookup ArithmeticFusedOuterBinderInputs ArithmeticFusedApplicationRange ArithmeticFusedOuterApplicationFamily
 ArithmeticFusedOuterApplicationChildren ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticBinaryConstructors ArithmeticAtomicNormalPromotion.
Module ArithmeticFusedOuterApplicationWindow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (child, Domain, Range, Function, Argument, Classifier).
Import ArithmeticFusedOuterApplicationChildren.ArithmeticFusedOuterApplicationChildren (ar, ctx, tm, ty, Child, NormalType).
Local Abbreviation scene:=ArithmeticFusedOuterApplicationFamily.scene.
Local Abbreviation arows:=ArithmeticFusedOuterApplicationFamily.earlier.
Local Abbreviation src:=ArithmeticFusedOuterApplicationFamily.source.
Local Abbreviation ready:=ArithmeticFusedFutureFamilyContext.ready.
Local Abbreviation normal:=ArithmeticFusedFutureFamilyBinder.normal.
Local Abbreviation floor0:=ArithmeticFusedFutureBinderChoice.source.
Local Abbreviation stride:=ArithmeticFusedPrepaidBudgetScale.stride.
Local Abbreviation abs0:=ArithmeticFusedPrepaidBudgetScale.absolute.
Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed.
Local Abbreviation narrow:=ArithmeticFusedFutureWindow.narrow.
Local Abbreviation result:=ArithmeticFusedOuterBinderInputs.result.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Section Actual.
Context (G:list formula) (O:parameters) (s:setup) (v:frame) (w cash Z M j T L g:term) (p:nat->term)
 (a:scene G O s v w cash Z M j T L g p).
Let b:=arows a. Let h:=src a. Let r:=ArithmeticFusedOuterApplicationFamily.ready a.
Let old:=ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.Started.
Let mo:=ArithmeticFusedFutureFamilyContext.facts r ArithmeticFusedFutureFamilyContext.OriginModel.
Definition parent:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin s) (arity v) (domain v) (app (p 2) (p 3)) (p 6)).
Proof. rewrite (ArithmeticFusedOuterApplicationFamily.arity_eq a),(ArithmeticFusedOuterApplicationFamily.domain_eq a);exact (ArithmeticFusedOuterApplicationChildren.parent h). Defined.
Definition typed i:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin s) (ar p i) (ctx p i) (tm p i) (ty p i)).
Proof. exact (ArithmeticFusedOuterApplicationChildren.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b h (Child i)). Defined.
Definition normals i:derives G (normal s (ar p i) (tm p i)).
Proof.
 pose proof (typed Function) as tf.
 pose proof (ArithmeticFusedFutureSourceNormality.classifier G s v _ _ _ _ mo old tf) as pn.
 pose proof (ArithmeticFusedFutureFamilyBinder.children G s v false _ _ _ old pn) as both.
 pose (sm:=and_right _ _ _ (ArithmeticFusedFutureSourceNormality.models G s v old)).
 pose proof (ArithmeticNormalAtomicView.normal_atomic G TApp _ _ _ _ _ (arity v) _ ltac:(discriminate) sm
  (ArithmeticFusedOuterApplicationFamily.normalized a)) as atom.
 pose proof (ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ (arity v) (p 2) (p 3) sm atom) as parts.
 rewrite (ArithmeticFusedOuterApplicationFamily.arity_eq a) in parts.
 destruct i.
 - exact (and_left _ _ _ both).
 - exact (and_right _ _ _ both).
 - eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact sm|exact (and_left _ _ _ parts)].
 - exact (and_right _ _ _ parts).
 - eapply ArithmeticFusedFutureSourceNormality.original;[exact mo|exact old|exact (ArithmeticFusedOuterApplicationChildren.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b h NormalType)].
Defined.
Definition span e (within:derives G (Le e (Add (stride O) (remaining v)))):derives G (Le e cash).
Proof.
 eapply transitive;[exact within|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;[apply (ArithmeticFusedSourceRange.debit G (remaining v) M j (stride O) (ArithmeticFusedOuterApplicationFamily.step_fits a))|exact (ArithmeticFusedOuterApplicationChildren.space b)].
Defined.
Definition time e (within:derives G (Le e (Add (stride O) (remaining v)))):
 derives G (Le (Add (floor0 (origin s)) e) (duration s)).
Proof.
 pose proof (ArithmeticFusedFutureFamilySetup.evidence (ArithmeticFusedOuterApplicationChildren.configured b)) as conf.
 unfold ArithmeticFusedFutureFamilySetup.requirements in conf.
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact (span e within)|field conf].
Defined.
Definition choose e (within:derives G (Le e (Add (stride O) (remaining v)))):derives G (ArithmeticFusedFutureWindow.result s v e).
Proof. exact (ArithmeticFusedOuterWindow.choose G s v e _ _ old parent (time e within)). Defined.
Definition at_window e I (within:derives G (Le e (Add (stride O) (remaining v)))) (fit:derives G (Le I (ArithmeticFusedApplicationRange.capacity s)))
 (selected:derives G (ArithmeticFusedFutureWindow.point s v e I)):ready G s (narrow v e I) w Z.
Proof. eapply ArithmeticFusedOuterWindow.at_frame;[exact r|exact (time e within)| |exact selected].
 eapply transitive;[exact fit|exact (ArithmeticFusedOuterApplicationFamily.table_room a)]. Defined.
Definition local e I i (same:i<>Range) (within:derives G (Le e (Add (stride O) (remaining v))))
 (atw:ready G s (narrow v e I) w Z):derives G (result O s (narrow v e I) (Succ g) (tm p i) (ty p i)).
Proof.
 assert (ak:ar p i=arity v) by (rewrite (ArithmeticFusedOuterApplicationFamily.arity_eq a);destruct i;first [reflexivity|contradiction]).
 assert (ck:ctx p i=domain v) by (rewrite (ArithmeticFusedOuterApplicationFamily.domain_eq a);destruct i;first [reflexivity|contradiction]).
 pose proof (ArithmeticFusedOuterApplicationChildren.strict _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b h i e (stride O)
   within (ArithmeticFusedOuterApplicationFamily.step_fits a)) as ih.
 unfold ArithmeticFusedOuterApplicationChildren.child_spec in ih. rewrite ak,ck in ih.
 pose proof (normals i) as nf;rewrite ak in nf.
 eapply ArithmeticFusedOuterEarlier.use;[exact atw|exact ih| |exact (ArithmeticFusedOuterApplicationFamily.memory a)|exact nf].
 eapply ArithmeticFusedPrepaidBudget.promote_to;[|exact (ArithmeticFusedOuterApplicationFamily.lookup a)].
 eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticFusedPrepaidBudgetScale.strict|apply ArithmeticAdditionCancellation.extend_right].
Defined.
End Actual.
End ArithmeticFusedOuterApplicationWindow.
Print Assumptions ArithmeticFusedOuterApplicationWindow.choose.
Print Assumptions ArithmeticFusedOuterApplicationWindow.local.
