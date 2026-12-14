(** Extending a flat spine increases its environment and context by one
    entry apiece. Each extension exposes a proper original body. That single
    decrease pays for both code bounds; computed argument codes are priced
    by their actual rank-one replacements. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticRawExponentBudget ArithmeticNumericEnvelopes ArithmeticEnvironmentCodeBudget ArithmeticWorkerBodyRankOneResult
 ArithmeticFusedRankOneReplaceBound ArithmeticFusedSpineOrigin.
Module ArithmeticFusedSpineLength.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation ext:=(binary GExtend).
Definition base w root:=Add root (Add w (ArithmeticWorkerBodyRankOneResult.code w)).
Definition seed w root:=ArithmeticNumericEnvelopes.ambient (base w root).
Definition entry w root j E:=ArithmeticEnvironmentCodeBudget.result Zero Zero (seed w root) j E.
Definition limit w root:=Exp (ArithmeticRawExponentBudget.exponent Zero (seed w root) (Add Zero root)).
Definition state w root j t C E:=And (Le (Add j t) root) (And (entry w root j C) (entry w root j E)).
Definition below G w root x (X:derives G (Le x (base w root))):derives G (ArithmeticPairEnvelope.envelope (seed w root) x).
Proof. eapply ArithmeticRawExponentBudget.code_smaller;[exact X|apply ArithmeticNumericEnvelopes.value_envelope]. Defined.
Definition start G w root C E (C0:derives G (Le C w)) (E0:derives G (Le E w)):derives G (state w root Zero root C E).
Proof.
 assert (W:derives G (Le w (base w root))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 apply and_intro;[eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive]|].
 apply and_intro;apply ArithmeticRawExponentBudget.input,below;eapply transitive;[exact C0|exact W|exact E0|exact W].
Defined.
Definition descend G w root j t b C E a u (H:derives G (state w root j t C E)) (B:derives G (Le (Succ b) t))
 (A:derives G (Le a (base w root))) (U:derives G (Le u (base w root))):
 derives G (state w root (Succ j) b (ext C a) (ext E u)).
Proof.
 apply and_intro.
 - eapply transitive;[|eapply and_left;exact H].
   eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
   eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone, B].
 - apply and_intro;eapply ArithmeticEnvironmentCodeBudget.extension.
   + eapply and_left;eapply and_right;exact H.
   + apply ArithmeticRawExponentBudget.input,below,A.
   + do 2 eapply and_right;exact H.
   + apply ArithmeticRawExponentBudget.input,below,U.
Defined.
Definition values G w root j t C E (H:derives G (state w root j t C E)):
 derives G (And (Le j root) (And (Le t root) (And (Le C (limit w root)) (Le E (limit w root))))).
Proof.
 assert (J:derives G (Le j root)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply and_left;exact H]).
 apply and_intro;[exact J|apply and_intro;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply and_left;exact H]|]].
 assert (cap:forall x,derives G (entry w root j x)->derives G (Le x (limit w root))).
 { intros x X;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply (ArithmeticCallEnvelope.enlarge _ _ (ArithmeticRawExponentBudget.exponent Zero (seed w root) (Add Zero root)));
   [apply ArithmeticRawExponentBudget.monotone,ArithmeticAdditionOrder.right_monotone,J|exact X]. }
 apply and_intro;apply cap;[eapply and_left;eapply and_right;exact H|do 2 eapply and_right;exact H].
Defined.
Definition origin G O K w root j k C n E F t A v U V a b c u (H:derives G (state w root j t C E))
 (D:derives G (ArithmeticFusedSpineOrigin.fields O K k C n E F t A v U V a b c))
 (small:derives G (Le u (ArithmeticWorkerBodyRankOneResult.code w))):
 derives G (state w root (Succ j) b (ext C a) (ext E u)).
Proof.
 eapply descend;[exact H|eapply and_left;do 2 eapply and_right;exact D| |].
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   eapply transitive;[|eapply and_left;eapply and_right;exact (values _ _ _ _ _ _ _ H)].
   eapply right_equality;[apply symmetry;eapply and_left;exact D|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
 - eapply transitive;[exact small|];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];apply ArithmeticDigitBounds.extend_left.
Defined.
Definition observed G O K w root j k C n E F t A v U V a b c u S R W T n0 k0 E0 arg
 (H:derives G (state w root j t C E)) (D:derives G (ArithmeticFusedSpineOrigin.fields O K k C n E F t A v U V a b c))
 (arg_run:derives G (ArithmeticFusedRankOneReplaceBound.input S R W T w n0 k0 E0 arg u)):
 derives G (And (state w root (Succ j) b (ext C a) (ext E u)) (And (Le (ext C a) (limit w root)) (Le (ext E u) (limit w root)))).
Proof.
 pose proof (origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H D (ArithmeticFusedRankOneReplaceBound.bound _ _ _ _ _ _ _ _ _ _ _ arg_run)) as X.
 apply and_intro;[exact X|do 2 eapply and_right;exact (values _ _ _ _ _ _ _ X)].
Defined.
End ArithmeticFusedSpineLength.
Print Assumptions ArithmeticFusedSpineLength.start.
Print Assumptions ArithmeticFusedSpineLength.observed.
