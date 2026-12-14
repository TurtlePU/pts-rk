(** Numeric insertion below a substitution cut preserves all three original
    variable cases and raises that cut by exactly one. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticIndexBump ArithmeticShiftIndexViewSyntax ArithmeticSubstitutionConstructors ArithmeticSubstitutionTransportLeaves.
Module ArithmeticSubstitutionLowerValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticShiftIndexViewSyntax.ArithmeticShiftIndexViewSyntax.
Definition bump_upper G k i a (H:derives G (ArithmeticIndexBump.bump k i a)) : derives G (Le a (Succ i)).
Proof.
 eapply or_elim;[exact H| |].
 - eapply left_equality;[apply symmetry;eapply and_right;apply here|apply successor_right,reflexive].
 - eapply left_equality;[apply symmetry;eapply and_right;apply here|apply reflexive].
Defined.
Definition below G W T j k v i h x c z (HM:derives G (model W T (Succ W)))
 (HC:derives G (fact T (Succ W) Code [v])) (HI:derives G (Le (Succ i) j))
 (HE:derives G (Eq x h)) (HP:derives G (point T (Succ W) k i h c z))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (and_left _ _ _ HP) as EH.
 assert (EX:derives G (Eq x (unary TVar c))) by (eapply transitivity;[exact HE|exact EH]).
 eapply ArithmeticSubstitutionTransportLeaves.values_transport;[exact EH|exact EX|].
 eapply (ArithmeticSubstitutionConstructors.copy _ true);[exact HM|exact HC|eapply and_left;eapply and_right;exact HP| |].
 - apply successor_monotone;eapply transitive;[eapply bump_upper;eapply and_right;eapply and_right;exact HP|exact HI].
 - exact (ArithmeticSubstitutionTransportLeaves.values_bound G W (Succ j) v h x _ _ EH EX HB).
Defined.
Definition selected G W T j k v h x c z (HM:derives G (model W T (Succ W)))
 (HC:derives G (fact T (Succ W) Code [v])) (HK:derives G (Le k j))
 (HE:derives G (Eq x v)) (HP:derives G (point T (Succ W) k j h c z))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (and_left _ _ _ HP) as EH.
 eapply ArithmeticSubstitutionTransportLeaves.values_transport;[exact EH|exact HE|].
 eapply ArithmeticSubstitutionConstructors.selected;[exact HM|exact HC| |].
 - eapply transport;[|eapply and_left;eapply and_right;exact HP].
   split;[apply eq_reflexivity|split;[eapply ArithmeticIndexBump.above_value;[exact HK|eapply and_right;eapply and_right;exact HP]|exact tt]].
 - exact (ArithmeticSubstitutionTransportLeaves.values_bound G W (Succ j) v h x _ _ EH HE HB).
Defined.
Definition above G W T j k v i h x c z d w (HM:derives G (model W T (Succ W)))
 (HC:derives G (fact T (Succ W) Code [v])) (HK:derives G (Le k j)) (HI:derives G (Le j i))
 (HP:derives G (point T (Succ W) k (Succ i) h c z))
 (HQ:derives G (point T (Succ W) k i x d w))
 (HB:derives G (Le (invoke Substitute [Succ j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
 pose proof (and_left _ _ _ HP) as EH;pose proof (and_left _ _ _ HQ) as EX.
 assert (KI:derives G (Le k i)) by (eapply transitive;[exact HK|exact HI]).
 eapply ArithmeticSubstitutionTransportLeaves.values_transport;[exact EH|exact EX|].
 eapply ArithmeticSubstitutionConstructors.above;[exact HM|exact HC| | |apply successor_monotone;exact HI|].
 - eapply transport;[|eapply and_left;eapply and_right;exact HP].
   split;[apply eq_reflexivity|split;[eapply ArithmeticIndexBump.above_value;[apply successor_right;exact KI|eapply and_right;eapply and_right;exact HP]|exact tt]].
 - eapply transport;[|eapply and_left;eapply and_right;exact HQ].
   split;[apply eq_reflexivity|split;[eapply ArithmeticIndexBump.above_value;[exact KI|eapply and_right;eapply and_right;exact HQ]|exact tt]].
 - exact (ArithmeticSubstitutionTransportLeaves.values_bound G W (Succ j) v h x _ _ EH EX HB).
Defined.
End ArithmeticSubstitutionLowerValues.
Print Assumptions ArithmeticSubstitutionLowerValues.below.
Print Assumptions ArithmeticSubstitutionLowerValues.selected.
Print Assumptions ArithmeticSubstitutionLowerValues.above.
