(** Actual hereditary constructors preserve the squared environment bound.
    Scope of the new entry is supplied by the proved polynomial Shift result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
 ArithmeticPairSquaring ArithmeticPolynomialEnvironmentBounds ArithmeticPolynomialEnvironmentSyntax.
Module ArithmeticPolynomialEnvironmentConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticPolynomialEnvironmentBounds.ArithmeticPolynomialEnvironmentBounds
 ArithmeticPolynomialEnvironmentSyntax.ArithmeticPolynomialEnvironmentSyntax.
Definition empty G W V S Z U n (MT:derives G (model Z S (Succ V) U (Succ Z)))
 (CT:derives G (Le (worker W) Z)) (HN:derives G (Le n W))
 (HE:derives G (Le (atom GEmpty) W)) : derives G (certificate Z U n Zero (atom GEmpty)).
Proof.
 pose proof (ArithmeticPairSquaring.lower G (atom GEmpty)) as HB.
 eapply introduce;[exact HB| |].
 - eapply ArithmeticHereditaryConstructors.shift_empty;[exact MT|].
   eapply transitive;[eapply shift_head;[exact HE|exact HB]|exact CT].
 - eapply ArithmeticHereditaryConstructors.scope_empty;[exact MT|].
   eapply transitive;[eapply scope_head;[exact HN|apply zero|exact HE|exact HB]|exact CT].
Defined.
Definition extension G W V S Z U n k E a F u
 (MT:derives G (model Z S (Succ V) U (Succ Z))) (CT:derives G (Le (worker W) Z))
 (HN:derives G (Le n W)) (HK:derives G (Le (Succ k) W))
 (HE:derives G (Le (binary GExtend E a) W))
 (HB:derives G (Le F (ArithmeticPairSquaring.square E)))
 (HP:derives G (fact U (Succ Z) EnvShift [E;F]))
 (HC:derives G (fact U (Succ Z) EnvScope [Succ n;k;F]))
 (HU:derives G (Le u (ArithmeticPairSquaring.square a)))
 (HS:derives G (ArithmeticCheckerFacts.fact S (Succ V) Shift [Zero;a;u]))
 (SU:derives G (ArithmeticCheckerFacts.fact S (Succ V) Scope [Succ n;u])) :
 derives G (certificate Z U n (Succ k) (binary GExtend E a)).
Proof.
 pose proof (ArithmeticPairSquaring.binary_bound G GExtend E a F u HB HU) as HF.
 eapply introduce;[exact HF| |].
 - eapply ArithmeticHereditaryConstructors.shift_extension;[exact MT|exact HP|exact HS|].
   eapply transitive;[eapply shift_head;[exact HE|exact HF]|exact CT].
 - eapply ArithmeticHereditaryConstructors.scope_extension;[exact MT|exact HC|exact SU|].
   eapply transitive;[eapply scope_head;[exact HN|exact HK|exact HE|exact HF]|exact CT].
Defined.
End ArithmeticPolynomialEnvironmentConstruction.
Print Assumptions ArithmeticPolynomialEnvironmentConstruction.extension.
