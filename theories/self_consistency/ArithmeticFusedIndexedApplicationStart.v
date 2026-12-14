(** Initialize the marked application path using the five original operand nodes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup
 ArithmeticFusedZeroSelection ArithmeticFusedFutureInsertions ArithmeticFusedFutureGuardedWorld ArithmeticFusedInsertionPaths ArithmeticFusedPathClosure
 ArithmeticFusedGradedLookup ArithmeticFusedPathAnnotation ArithmeticFusedJointPathLambda ArithmeticFusedIndexedApplicationVertex
 ArithmeticFusedIndexedApplicationPathSyntax ArithmeticFusedIndexedApplicationSquare.
Module ArithmeticFusedIndexedApplicationStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module H:=ArithmeticFusedInsertionPaths.ArithmeticFusedInsertionPaths.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module T:=ArithmeticFusedJointPathLambda.ArithmeticFusedJointPathLambda.
Module P:=ArithmeticFusedIndexedApplicationVertex.ArithmeticFusedIndexedApplicationVertex.
Module X:=ArithmeticFusedIndexedApplicationPathSyntax.ArithmeticFusedIndexedApplicationPathSyntax.
Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation app:=(binary TApp). Local Abbreviation node:=H.node.
Local Abbreviation ctx q n D:=(fact (Q.scope_table q) (Succ (Q.scope_bound q)) Context [n;D]).
Local Abbreviation seen j n x:=(ArithmeticFusedPathAnnotation.state (W.core (T.world j)) (T.width0 j) (T.nodes j) (T.nt j) (T.supp j) (T.st j) n x).
Definition node_fit G P n D A V (q:=W.core P) (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (sc:derives G (ctx q n D)) (ba:derives G (Le A (Q.src_bound q))) (bs:derives G (Le V (Q.src_bound q))):
 derives G (Le (node Zero n D A V) (H.limit P)).
Proof.
 assert (bc:derives G (Le (Q.scope_bound q) (H.box P))) by
 (unfold H.box;eapply transitive;[exact (ArithmeticTypingOffsetModels.scope_context_bound G q mq)|eapply transitive with (t:=ArithmeticFusedFutureInsertions.box q);
 [unfold ArithmeticFusedFutureInsertions.box;ArithmeticFusedZeroSelection.pick|apply ArithmeticDigitBounds.extend_left]]).
 assert (bsrc:derives G (Le (Q.src_bound q) (H.box P))) by
 (eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound G q mq)|exact bc]).
 eapply H.node_bound;[apply zero| | |eapply transitive;[exact ba|exact bsrc]|eapply transitive;[exact bs|exact bsrc]].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Context [n;D] 0 sc)|].
   eapply transitive;[exact bc|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Context [n;D] 1 sc)|exact bc].
Defined.
Definition start G p n D f u A B V s (j:=P.joint p) (world:=T.world j) (q:=W.core world)
 (ann:T.ann j=node Zero n D A (sort (T.rank j))) (child:T.child j=node Zero (Succ n) (ext D A) B (sort (P.sort_b p)))
 (head:P.head_node p=node Zero n D f (pi A B)) (arg:P.arg_node p=node Zero n D u A)
 (classifier:P.class_node p=node Zero n D V (sort (P.sort_b p)))
 (src:derives G (ArithmeticFusedGradedLookup.state q (T.seed j) (T.grade j) n D))
 (dst:derives G (ArithmeticFusedGradedLookup.state q (T.seed j) (Succ (T.grade j)) (Succ n) (ext D A)))
 (bann:derives G (Le (T.ann j) (H.limit world))) (bchild:derives G (Le (T.child j) (H.limit world)))
 (bhead:derives G (Le (P.head_node p) (H.limit world))) (barg:derives G (Le (P.arg_node p) (H.limit world)))
 (bclass:derives G (Le (P.class_node p) (H.limit world)))
 (aok:derives G (seen j n A)) (pok:derives G (seen j n (pi A B))) (uok:derives G (seen j n u)) (vok:derives G (seen j n V))
 (sq:derives G (ArithmeticFusedIndexedApplicationSquare.state q (W.price world) (P.cost p) n u B V (P.number p) s))
 (bf:derives G (Le f (Q.offset_bound q))) (bu:derives G (Le u (Q.offset_bound q))) (ba:derives G (Le A (Q.offset_bound q)))
 (bb:derives G (Le B (Q.offset_bound q))) (bs:derives G (Le s (Q.offset_bound q))):
 derives G (X.motive p n Zero n D (app f u) V).
Proof.
 apply and_intro;[apply symmetry,arithmetic,addition_zero|]. eapply X.package;[exact bf|exact bu|exact ba|exact bb|exact bs|].
 apply and_intro;[apply eq_reflexivity|apply and_intro;[|exact sq]]. unfold P.terms;fold j.
 apply and_intro.
 - apply and_intro;[exact aok|apply and_intro;[|apply and_intro;[exact src|apply and_intro;[exact dst|]]]].
   + rewrite <-ann;apply ArithmeticFusedPathClosure.identity,bann.
   + rewrite <-child;apply ArithmeticFusedPathClosure.identity,bchild.
 - apply and_intro;[|apply and_intro;[|apply and_intro]].
   + rewrite <-head;apply ArithmeticFusedPathClosure.identity,bhead.
   + rewrite <-arg;apply ArithmeticFusedPathClosure.identity,barg.
   + rewrite <-classifier;apply ArithmeticFusedPathClosure.identity,bclass.
   + apply and_intro;[exact pok|apply and_intro;assumption].
Defined.
End ArithmeticFusedIndexedApplicationStart.
Print Assumptions ArithmeticFusedIndexedApplicationStart.start.
Print Assumptions ArithmeticFusedIndexedApplicationStart.node_fit.
