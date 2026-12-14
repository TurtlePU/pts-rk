(** The annotation follows the same insertion as the main path. Its
    classifier is the unchanged literal sort of the strict source premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticAdditionOrder ArithmeticAdditionAssociativity
 ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticFusedFutureEntry ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureInsertionBinder ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths
 ArithmeticFusedLookupRecovery ArithmeticTypedEnvironmentSyntax.
Module ArithmeticFusedAnnotationEdge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation sort:=(unary StructuralCodes.TSort).
Local Abbreviation ctx P n X:=(fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [n;X]).
Local Abbreviation ty P:=(ArithmeticTypedEnvironmentSyntax.typing (ArithmeticFusedFutureEntry.readout (W.core P))).
Local Abbreviation off P:=(ArithmeticTypingOffsetOrigin.offset (W.core P)).
Local Ltac field H0:=first [exact H0|exact (and_left _ _ _ H0)|let J:=constr:(and_right _ _ _ H0) in field J].

Definition request G P n D d I k X t u rank i
 (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core P)))
 (world:derives G (W.world P d I n D k X))
 (source:derives G (ctx (W.core P) n D))
 (r:derives G (fact (Q.src_original (W.core P)) (Succ (Q.src_bound (W.core P))) Natural [rank;i]))
 (rfit:derives G (Le (sort rank) (Q.src_bound (W.core P))))
 (shift:derives G (off P k d t u)) :
 derives G (W.possible P n D t (sort rank) d I k X u (sort rank)).
Proof.
 apply and_intro;[exact world|apply and_intro;[exact shift|]].
 eapply ArithmeticFusedFutureInsertionBinder.grade_shift;[exact m|field world|exact source|exact r|exact rfit].
Defined.

Definition append G P start a n D d I k X t u rank
 (prior:derives G (H.path P start (node a n D t (sort rank))))
 (charge:derives G (Le (Add a d) (W.reach P)))
 (ask:derives G (W.possible P n D t (sort rank) d I k X u (sort rank)))
 (lookup:derives G (ArithmeticFusedLookupRecovery.result (W.core P) (Add n d) X)) :
 derives G (H.path P start (node (Add a d) (Add n d) X u (sort rank))).
Proof.
 eapply H.compose;[exact prior|].
 eapply (H.edge G P a n D t (sort rank) d I k X u (sort rank));[exact charge|apply and_intro;assumption].
Defined.

Definition typed G P start a n D d I k X t u rank
 (prior:derives G (H.path P start (node a n D t (sort rank))))
 (strict:derives G (H.validity P start))
 (ask:derives G (W.possible P n D t (sort rank) d I k X u (sort rank))) :
 derives G (ty P (Add n d) X u (sort rank)).
Proof. eapply W.use;[exact (H.observe G P start a n D t (sort rank) strict prior)|exact ask]. Defined.
End ArithmeticFusedAnnotationEdge.
Print Assumptions ArithmeticFusedAnnotationEdge.request.
Print Assumptions ArithmeticFusedAnnotationEdge.append.
Print Assumptions ArithmeticFusedAnnotationEdge.typed.
