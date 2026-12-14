(** Actual binary children, original binder cutoffs and exact count addition. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticScopeViews
 ArithmeticScopeWeakeningSteps ArithmeticShiftNodeView ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardConstructors ArithmeticStandardBounds
 ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax ArithmeticStandardShiftCarrier.
Module ArithmeticStandardShiftNodeValues.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticStandardShiftSetup.ArithmeticStandardShiftSetup ArithmeticStandardShiftSyntax.ArithmeticStandardShiftSyntax
 ArithmeticStandardShiftCarrier.ArithmeticStandardShiftCarrier.
Definition values G q P n k t h a b i j x y u r v aa bb xx yy
 (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (H1:derives G (at_code P x)) (H2:derives G (at_code P y))
 (HS:derives G (scope P n (binary (tag q) x y)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x)) (HB:derives G (source P (next q n) b j y))
 (HI:derives G (shifted P k t u)) (HJ:derives G (shifted P k (binary (tag q) a b) r))
 (IP:derives G (ArithmeticShiftNodeView.point q (shift_table P) (Succ (shift_bound P)) k a b r aa bb))
 (OP:derives G (ArithmeticShiftNodeView.point q (shift_table P) (Succ (shift_bound P)) k x y v xx yy))
 (BC:derives G (Le (ArithmeticStandardProgram.query (Succ n) u (Add h (Add i j)) v) (new_standard_bound P))) :
 derives G (output P n u (Add h (Add i j)) v).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q (scope_bound P) (scope_table P) n x y (scope_model G P HM) HS) as C.
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;eapply and_left;exact OP|].
 eapply (ArithmeticStandardConstructors.binary_intro _ _ _ _ _ q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end));
 [destruct q;reflexivity|exact (target_standard G P HM)| | | |].
 - exact (use_at G P x n k a i aa xx H1 HK (and_left _ _ _ C) HA (and_left _ _ _ (and_right _ _ _ IP)) (and_left _ _ _ (and_right _ _ _ OP))).
 - replace (next q (Succ n)) with (Succ (next q n)) by (destruct q;reflexivity).
   exact (use_at G P y (next q n) (next q k) b j bb yy H2 (ArithmeticScopeWeakeningSteps.next_monotone G q k n HK)
   (and_right _ _ _ C) HB (and_right _ _ _ (and_right _ _ _ IP)) (and_right _ _ _ (and_right _ _ _ OP))).
 - eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|eapply and_left;exact IP|].
   exact (head_transport G P n k t h (binary (tag q) a b) u r HM HK HP HI HJ).
 - eapply left_equality;[apply ArithmeticFactTransport.call_equal|exact BC].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;exact OP|exact tt]]]].
Defined.
End ArithmeticStandardShiftNodeValues.
Print Assumptions ArithmeticStandardShiftNodeValues.values.
