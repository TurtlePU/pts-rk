(** Source-normality inversion and actual binder allocation for the ORIGINAL
    typing family. The target root Wf is the fixed theorem supplied by root
    initialization, not a new invariant assumed at a recursive child. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureSourceNormality
 ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureTypingDepth
 ArithmeticFusedFuturePhysicalBinder ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureGuardedFrame ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticBinaryConstructors.
Module ArithmeticFusedFutureFamilyBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation C s:=(ArithmeticFusedFutureBinderChoice.source (origin s)).
Definition normal s k t:=ArithmeticNormalizedFacts.fact (src_normal s) (Succ (C s)) ArithmeticNormalizedProgram.Normal [k;t].
Definition root s n:=ArithmeticNormalizedFacts.fact (ArithmeticTypingOffsetParameters.src_aux (target s))
 (Succ (ArithmeticTypingOffsetParameters.src_bound (target s))) ArithmeticNormalizedProgram.Wf [n;original_target s].
Definition children G s v (lam:bool) k A b (h:derives G (start s v))
 (nf:derives G (normal s k (binary (if lam then TLam else TPi) A b))):
 derives G (And (normal s k A) (normal s (Succ k) b)).
Proof.
 pose proof (and_right _ _ _ (ArithmeticFusedFutureSourceNormality.models G s v h)) as model.
 destruct lam.
 - exact (ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ k A b model nf).
 - eapply (ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.PiNode _ _ _ _ _ k A b model).
   eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|exact model|exact nf].
Defined.
Definition allocate G s v A g gi Y V t U
 (aligned:tick v=passed v)
 (mo:derives G (conditions (origin s))) (h:derives G (start s v)) (kept:derives G (stored_for true s v))
 (space:derives G (Le (Add (C s) (remaining v)) (duration s)))
 (rt:derives G (root s (target_depth v)))
 (typed_domain:derives G (typing (origin s) (arity v) (domain v) A (unary TSort g)))
 (nf:derives G (normal s (arity v) A))
 (num:derives G (fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) Natural [g;gi]))
 (computed:derives G (ArithmeticFusedFutureGuardedResult.point (local s v) (ArithmeticFusedFutureGuardedFrame.worlds s v)
  A (unary TSort g) Y V))
 (child:derives G (typing (origin s) (Succ (arity v)) (binary GExtend (domain v) A) t U)):
 derives G (ArithmeticFusedFuturePhysicalBinder.step_for true s v A Y).
Proof.
 eapply (ArithmeticFusedFutureTypedBinder.allocate_for true G s v A g gi Y V t U).
 - exact h.
 - exact kept.
 - unfold ArithmeticFusedFutureTypingDepth.aligned;rewrite aligned;apply eq_reflexivity.
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact space].
 - exact rt.
 - exact (ArithmeticFusedFutureSourceNormality.original G s v _ _ mo h typed_domain).
 - exact nf.
 - exact (ArithmeticFusedFutureSourceNormality.numeral G s v g gi mo h num).
 - exact (and_left _ _ _ computed).
 - exact (ArithmeticFusedFutureSourceNormality.original G s v _ _ mo h child).
Defined.
End ArithmeticFusedFutureFamilyBinder.
Print Assumptions ArithmeticFusedFutureFamilyBinder.children.
Print Assumptions ArithmeticFusedFutureFamilyBinder.allocate.
