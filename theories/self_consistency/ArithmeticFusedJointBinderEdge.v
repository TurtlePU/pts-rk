(** The annotation and binder body advance at the same actual insertion,
    using the same shifted declaration in the typing and child context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureWindow
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedPathClosure ArithmeticFusedGradedPaths
 ArithmeticFusedGradedLookup ArithmeticFusedGradedFunding ArithmeticFusedGradedPhysical
 ArithmeticFusedFutureEntry ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedEnvironmentWidth ArithmeticFusedAnnotationEdge ArithmeticFusedPathAnnotation.
Module ArithmeticFusedJointBinderEdge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module C:=ArithmeticFusedPathClosure.ArithmeticFusedPathClosure.
Module P:=ArithmeticFusedGradedPaths.ArithmeticFusedGradedPaths.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module F:=ArithmeticFusedGradedFunding.ArithmeticFusedGradedFunding.
Module A:=ArithmeticFusedPathAnnotation.ArithmeticFusedPathAnnotation.
Local Abbreviation ext:=(binary StructuralCodes.GExtend).
Local Abbreviation sort:=(unary StructuralCodes.TSort).
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let J:=constr:(and_right _ _ _ H) in field J].

Section Physical.
Variables (G:list formula) (s:setup) (v:frame) (w Z:term)
 (ready:ArithmeticFusedFutureFamilyContext.ready G s v w Z)
 (root reach g N H V T r i ann child:term).
Let price:=ArithmeticFusedEnvironmentWidth.limit (bound s).
Let world:=W.Parameters (target s) root reach price.
Let seed:=F.seed s.
Let ann_state:=A.state (target s) (bound s) N H V T.
Let state:=L.state (target s) seed.
Let ann_path a n D b:=P.path world seed g ann (node a n D b (sort r)).
Let child_path a n D t B:=P.path world seed (Succ g) child (node a n D t B).
Variables (horizon:derives G (Le reach (duration s)))
 (grade:derives G (Le (Succ g) (Add (bound s) (duration s))))
 (aux:derives G (A.models (target s) (bound s) N H V T))
 (rn:derives G (fact (Q.src_original (target s)) (Succ (Q.src_bound (target s))) Natural [r;i]))
 (rfit:derives G (Le (sort r) (Q.src_bound (target s))))
 (strict:derives G (P.validity world seed g ann)).

Variables (a n D b d I k X b' t B t' B' : term)
 (prior:derives G (ann_state n b)) (trail:derives G (ann_path a n D b))
 (retained:derives G (child_path a (Succ n) (ext D b) t B))
 (src:derives G (state g n D)) (child_src:derives G (state (Succ g) (Succ n) (ext D b)))
 (dst:derives G (state g (Add n d) X))
 (edge:derives G (W.world world d I n D k X))
 (bd:derives G (Le (Add a d) reach)) (depth:derives G (Le (Add n d) (bound s)))
 (annotation:derives G (off (target s) k d b b'))
 (subject:derives G (off (target s) (Succ k) d t t'))
 (classifier:derives G (off (target s) (Succ k) d B B')).
Let destination:=And (ann_state (Add n d) b')
 (And (ann_path (Add a d) (Add n d) X b')
 (And (state (Succ g) (Add (Succ n) d) (ext X b'))
      (child_path (Add a d) (Add (Succ n) d) (ext X b') t' B'))).

(** The observer is used at this particular funded edge only. *)
Definition advance_observed
 (observe:derives G (W.possible world n D b (sort r) d I k X b' (sort r))->
   derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (target s)) (Add n d) X b' (sort r))):
 derives G destination.
Proof.
 pose proof (ArithmeticFusedFutureWindow.prefix G s v
   (ArithmeticFusedFutureFamilyContext.facts ready ArithmeticFusedFutureFamilyContext.Started)) as valid.
 pose proof (ArithmeticFusedAnnotationEdge.request G world n D d I k X b b' r i
   valid edge ltac:(field (and_right _ _ _ src)) rn rfit annotation) as ask.
 pose proof (observe ask) as typed.
 assert (bn:derives G (Le n price)).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive;[exact depth|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (bb:derives G (Le b price)).
 { eapply transitive;[field prior|apply ArithmeticDigitBounds.extend_left]. }
 pose proof (ArithmeticFusedGradedPhysical.lift G s v w Z ready root reach g n D d I k X b b' r i t B t' B'
   edge horizon dst grade ltac:(field (and_right _ _ _ child_src)) (and_left _ _ _ prior)
   annotation bn bb rn typed subject classifier) as lifted.
 apply and_intro.
 - exact (A.physical_after G s v w Z ready root reach N H V T n D d I k X b b'
     edge aux prior annotation depth).
 - apply and_intro.
   + unfold ann_path in *;eapply C.compose;[exact trail|].
     eapply (P.edge G world seed g a n D b (sort r) d I k X b' (sort r));[exact bd|].
     apply and_intro;[apply and_intro;[exact ask|field dst]|field dst].
   + apply and_intro;[field lifted|].
     unfold child_path in *;eapply C.compose;[exact retained|].
     eapply (P.edge G world seed (Succ g) a (Succ n) (ext D b) t B d I (Succ k) (ext X b') t' B');[exact bd|].
     apply and_intro;[apply and_intro;[field lifted|field (and_right _ _ _ lifted)]|field (and_right _ _ _ lifted)].
Defined.
Definition advance:derives G destination.
Proof.
 apply advance_observed;intro ask.
 exact (W.use _ world n D b (sort r) d I k X b' (sort r)
   (P.observe G world seed g ann a n D b (sort r) strict trail) ask).
Defined.
End Physical.
End ArithmeticFusedJointBinderEdge.
Print Assumptions ArithmeticFusedJointBinderEdge.advance_observed.
Print Assumptions ArithmeticFusedJointBinderEdge.advance.
