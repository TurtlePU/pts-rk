(** Initial and successor prefix variables use actual Lookup and Shift.
    Their typing is reconstructed from Wf in the selected target model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticFactTransport ArithmeticLookupConstructors
 ArithmeticNumericConstructors ArithmeticAuxiliaryTypingConstructors ArithmeticIndexBump
 ArithmeticShiftIndexViewSyntax ArithmeticPrefixVariableSyntax.
Module ArithmeticPrefixVariableConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticPrefixVariableSyntax.ArithmeticPrefixVariableSyntax.
Definition initial G B R n D A V
 (HM:derives G (model B R (Succ B)))
 (HD:derives G (fact R (Succ B) Code [D]))
 (HS:derives G (fact R (Succ B) Shift [Zero;A;V]))
 (HN:derives G (Le (invoke Natural [Zero;Zero]) B))
 (HL:derives G (Le (invoke Lookup [binary GExtend D A;Zero;V]) B)) :
 derives G (point B R (Succ n) (binary GExtend D A) (unary TVar Zero) V Zero Zero).
Proof. apply and_intro;[apply eq_reflexivity|apply and_intro].
 - exact (ArithmeticNumericConstructors.zero G B R HM HN).
 - apply and_intro;[apply successor_monotone,zero|exact (ArithmeticLookupConstructors.zero G B R D A V HM HD HS HL)].
Defined.
Definition shifted_point G B R n D u A a i E v V b j
 (HM:derives G (model B R (Succ B)))
 (HP:derives G (point B R n D u A a i))
 (HV:derives G (ArithmeticShiftIndexViewSyntax.point R (Succ B) Zero i v b j))
 (HE:derives G (fact R (Succ B) Code [E]))
 (HS:derives G (fact R (Succ B) Shift [Zero;A;V]))
 (HL:derives G (Le (invoke Lookup [binary GExtend D E;Succ i;V]) B)) :
 derives G (point B R (Succ n) (binary GExtend D E) v V b j).
Proof.
 pose proof (ArithmeticIndexBump.above_value G Zero i j (zero G i) (and_right _ _ _ (and_right _ _ _ HV))) as HJ.
 apply and_intro;[eapply and_left;exact HV|apply and_intro;[eapply and_left;eapply and_right;exact HV|apply and_intro]].
 - eapply left_equality;[apply successor,symmetry;exact HJ|apply successor_monotone;eapply and_left;do 2 eapply and_right;exact HP].
 - eapply ArithmeticFactTransport.transport;
   [|exact (ArithmeticLookupConstructors.successor G B R D E i A V HM HE (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) HS HL)].
   split;[apply eq_reflexivity|split;[apply symmetry;exact HJ|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition typed_point G B R W T n D u A a i
 (HM:derives G (ArithmeticNormalizedFacts.model W R (Succ B) T (Succ W)))
 (HB:derives G (Le B W))
 (HD:derives G (ArithmeticNormalizedFacts.fact T (Succ W) ArithmeticNormalizedProgram.Wf [n;D]))
 (HP:derives G (point B R n D u A a i))
 (HH:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;u;A]) W)) :
 derives G (ArithmeticNormalizedFacts.fact T (Succ W) ArithmeticNormalizedProgram.Typing [n;D;u;A]).
Proof.
 pose proof (and_left _ _ _ HP) as HE.
 eapply ArithmeticFactTransport.transport with (xs:=[n;D;unary TVar a;A]).
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HE|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticAuxiliaryTypingConstructors.variable;
   [exact HM|exact HB|exact HD|eapply and_left;eapply and_right;exact HP|do 3 eapply and_right;exact HP|eapply and_left;do 2 eapply and_right;exact HP|].
   eapply left_equality;[|exact HH].
   apply ArithmeticFactTransport.call_equal.
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticPrefixVariableConstructors.
Print Assumptions ArithmeticPrefixVariableConstructors.initial.
Print Assumptions ArithmeticPrefixVariableConstructors.shifted_point.
Print Assumptions ArithmeticPrefixVariableConstructors.typed_point.
