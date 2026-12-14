(** The finite raw substitution table bounds every intermediate image,
    including the shifted argument entering a binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticSuccessorDeductions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds
 ArithmeticFactTransport ArithmeticModelCarrier ArithmeticNormalEnvironmentBounds ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticNormalCallBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax ArithmeticNormalConstructors
 ArithmeticNormalAtomicView ArithmeticAtomicNormalPromotion ArithmeticNormalInversion ArithmeticNormalShift ArithmeticNormalViews ArithmeticReadbackNodeCases
 ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticWorkerBodyAtomicSyntax.
Module ArithmeticWorkerBodyAtomicFields.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition field G P W R j op xs (M:derives G (models P W R)) (F:derives G (fact R (Succ W) op xs)) :
 derives G (Le (nth j xs Zero) (worker_bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G R (Succ W) op xs j F)|do 2 eapply and_right;exact M]. Defined.
Definition base G P n t (B:derives G (Le (Add n t) (fuel P))) : derives G (Le n (fuel P)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]. Defined.
Definition first G P n a t (A:derives G (Le (Succ a) t)) (B:derives G (Le (Add n t) (fuel P))) :
 derives G (Le (Add n a) (fuel P)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticCallBounds.forget_successor;exact A]|exact B]. Defined.
Definition second G q P n a t (A:derives G (Le (Succ a) t)) (B:derives G (Le (Add n t) (fuel P))) :
 derives G (Le (Add (next q n) a) (fuel P)).
Proof. destruct q;[| |exact (first G P n a t A B)].
 all:eapply transitive;[|exact B];eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|];
 eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.monotone;[apply reflexive|exact A]].
Defined.
Definition head G P n t (M:derives G (conditions P)) (S:derives G (Le n (Succ (fuel P)))) (B:derives G (Le t (worker_bound P))) :
 derives G (Le (ArithmeticNormalCallBounds.both_head n t) (normal_bound P)).
Proof. eapply ArithmeticNormalEnvironmentBounds.normal_head;[exact (capacities _ _ M)|exact S|exact B]. Defined.
Definition lifted G P W R n x y (M:derives G (models P W R)) (N:derives G (Le n (fuel P)))
 (A:derives G (seen false P n x)) (F:derives G (fact R (Succ W) Shift [Zero;x;y])) : derives G (seen false P (Succ n) y).
Proof.
 pose proof (and_left _ _ _ M) as MP.
 pose proof (field G P W R 2 Shift [Zero;x;y] M F) as BY.
 pose proof (ArithmeticNormalEnvironmentBounds.lower _ _ _ _ _ _ n (capacities _ _ MP) N) as bounds.
 assert (WW:derives G (Le (worker_bound P) (syntax_bound P))).
 { eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope [Succ n;worker_bound P] 1)|eapply and_left;exact bounds]. }
 eapply (ArithmeticNormalShift.normal_shift _ false);[exact (original_model _ _ MP)|exact (normal_model _ _ MP)|exact A| | |].
 - eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[do 2 eapply and_right;exact M|exact WW]|eapply and_left;eapply and_right;exact M|exact (original_model _ _ MP)|exact F].
 - eapply transitive;[apply ArithmeticNormalEnvironmentBounds.call_two_mono;[apply reflexive|exact BY]|eapply and_left;exact bounds].
 - eapply head;[exact MP|apply successor_monotone;exact N|exact BY].
Defined.
Definition promote G mode P n x (M:derives G (conditions P)) (A:derives G (seen false P n x)) :
 derives G (seen mode P n x).
Proof. destruct mode;[eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact (normal_model _ _ M)|exact A]|exact A]. Defined.
Definition sort_or_variable G mode var P n a (M:derives G (conditions P))
 (C:derives G (scope P n (unary (ArithmeticNormalConstructors.leaf_tag var) a)))
 (B:derives G (Le (ArithmeticNormalCallBounds.both_head n (unary (ArithmeticNormalConstructors.leaf_tag var) a)) (normal_bound P))) :
 derives G (seen mode P n (unary (ArithmeticNormalConstructors.leaf_tag var) a)).
Proof. eapply promote;[exact M|];eapply (ArithmeticNormalConstructors.leaf _ var);
 [exact (normal_model _ _ M)|exact C|eapply transitive;[apply (ArithmeticNormalCallBounds.kind_bound _ false)|exact B]]. Defined.
Definition as_root G mode q P n a b (M:derives G (conditions P)) (H:derives G (seen mode P n (binary (tag q) a b))) :
 derives G (seen (normal q) P n (binary (tag q) a b)).
Proof. destruct q,mode;try exact H;try solve [eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|exact (normal_model _ _ M)|exact H]].
 eapply promote;[exact M|exact H]. Defined.
Definition finish_root G mode q P n a b x y (M:derives G (conditions P))
 (old:derives G (seen mode P (Succ n) (binary (tag q) a b)))
 (F:derives G (seen (normal q) P n (binary (tag q) x y))) : derives G (seen mode P n (binary (tag q) x y)).
Proof. destruct q,mode;try exact F;try solve [apply (promote _ _ P);assumption].
 eapply false_elim,ArithmeticNormalInversion.atomic_no_lambda;[exact (normal_model _ _ M)|exact old]. Defined.
End ArithmeticWorkerBodyAtomicFields.
