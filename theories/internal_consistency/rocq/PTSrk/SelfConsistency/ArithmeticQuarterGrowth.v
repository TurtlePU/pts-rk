(** For a quarter q of the binary length l, 4q <= l < 4q+4. Beyond the
    fixed threshold, 2^q already pays for l+1. All inequalities are in EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticOrderDifference ArithmeticHalvingDeductions ArithmeticHalvingOrder
 ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticNumeralDeductions ArithmeticNumeralExponent
 ArithmeticExponentLaws ArithmeticFormulaActions.
Module ArithmeticQuarterGrowth.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions
 ArithmeticHalvingDeductions.ArithmeticHalvingDeductions ArithmeticFormulaActions.ArithmeticFormulaActions.
Definition twice q:=Add q q.
Definition four q:=twice (twice q).
Definition plus4 q:=Succ (Succ (Succ (Succ q))).
Definition room q:=plus4 (four q).
Local Definition twice_eq G s t (E:derives G (Eq s t)) : derives G (Eq (twice s) (twice t)).
Proof. apply addition;exact E. Defined.
Local Definition twice_le G s t (H:derives G (Le s t)) : derives G (Le (twice s) (twice t)).
Proof. apply ArithmeticAdditionOrder.monotone;exact H. Defined.
Local Definition four_next G q : derives G (Eq (four (Succ q)) (plus4 (four q))).
Proof.
 eapply transitivity;[apply twice_eq,double_successor|].
 eapply transitivity;[apply double_successor|]. do 2 apply successor;apply double_successor.
Defined.
Local Definition four_add G t : derives G (Eq (Add t (numeral 4)) (plus4 t)).
Proof.
 do 4 (eapply transitivity;[apply arithmetic,addition_successor|apply successor]).
 apply arithmetic,addition_zero.
Defined.
Local Definition room_step G q (H:derives G (Le (room q) (Exp q))) : derives G (Le (room (Succ q)) (Exp (Succ q))).
Proof.
 eapply left_equality;[apply symmetry;do 4 apply successor;apply four_next|].
 eapply left_equality;[apply four_add|].
 eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
 apply ArithmeticAdditionOrder.monotone;[exact H|].
 eapply ArithmeticOrderDeductions.transitive;[|exact H]. do 4 apply successor_monotone;apply zero.
Defined.
Local Definition base G : derives G (Le (room (numeral 16)) (Exp (numeral 16))).
Proof.
 eapply left_equality;[apply symmetry;do 4 apply successor;eapply transitivity;
   [apply twice_eq,ArithmeticNumeralDeductions.add|apply ArithmeticNumeralDeductions.add]|].
 eapply ArithmeticOrderDeductions.transitive with (t:=Exp (numeral 7)).
 - eapply right_equality;[apply symmetry,ArithmeticNumeralExponent.power|].
   apply (numeral_order 68 128);lia.
 - apply ArithmeticExponentLaws.monotone,numeral_order;lia.
Defined.
Local Definition room_equal G s t (E:derives G (Eq s t)) : derives G (Eq (room s) (room t)).
Proof. do 4 apply successor;do 2 apply twice_eq;exact E. Defined.
Definition shifted : derives [] (All (Le (room (Add (numeral 16) (Var 0))) (Exp (Add (numeral 16) (Var 0))))).
Proof.
 apply induct;[constructor| |].
 - change (derives [] (Le (room (Add (numeral 16) Zero)) (Exp (Add (numeral 16) Zero)))).
   eapply left_equality;[apply symmetry,room_equal;apply arithmetic,addition_zero|].
   eapply right_equality;[apply symmetry,exponential;apply arithmetic,addition_zero|apply base].
 - apply all_intro,imp_intro.
   match goal with |-derives ?C _=>change (derives C (Le (room (Add (numeral 16) (Succ (Var 0)))) (Exp (Add (numeral 16) (Succ (Var 0)))))) end.
   eapply left_equality;[apply symmetry,room_equal;apply arithmetic,addition_successor|].
   eapply right_equality;[apply symmetry,exponential;apply arithmetic,addition_successor|apply room_step,here].
Defined.
Definition growth G q (H:derives G (Le (numeral 16) q)) : derives G (Le (room q) (Exp q)).
Proof.
 eapply ex_elim;[exact (ArithmeticOrderDifference.total G (numeral 16) q H)|].
 match goal with |-derives ?C _=>change (derives C (Le (room (shift_term q)) (Exp (shift_term q)))) end.
 match goal with |-derives (?F::?C) _=>pose proof (and_right _ _ _ (here C F)) as E end.
 eapply left_equality;[apply symmetry,room_equal;exact E|].
 eapply right_equality;[apply symmetry,exponential;exact E|].
 exact (all_elim _ _ (Var 0) (closed _ _ shifted)).
Defined.
Definition quarters G l k q (HK:derives G (half l k)) (HQ:derives G (half k q))
 (HL:derives G (Le (numeral 64) l)) :
 derives G (And (Le (numeral 16) q) (And (Le (four q) l) (Le (Succ l) (Exp q)))).
Proof.
 assert (half_n:forall n,derives G (half (numeral (n+n)) (numeral n))).
 { intro n;apply or_left,symmetry,ArithmeticNumeralDeductions.add. }
 pose proof (ArithmeticHalvingOrder.monotone G (numeral 64) l (numeral 32) k (half_n 32) HK HL) as BK.
 pose proof (ArithmeticHalvingOrder.monotone G (numeral 32) k (numeral 16) q (half_n 16) HQ BK) as BQ.
 apply and_intro;[exact BQ|apply and_intro].
 - eapply ArithmeticOrderDeductions.transitive;[apply twice_le;exact (ArithmeticHalvingOrder.lower _ _ _ HQ)|
   exact (ArithmeticHalvingOrder.lower _ _ _ HK)].
 - eapply ArithmeticOrderDeductions.transitive;[|apply growth;exact BQ].
   apply successor_monotone. eapply ArithmeticOrderDeductions.transitive;[exact (ArithmeticHalvingOrder.upper _ _ _ HK)|].
   apply successor_monotone. eapply right_equality;[apply double_successor|].
   apply twice_le;exact (ArithmeticHalvingOrder.upper _ _ _ HQ).
Defined.
End ArithmeticQuarterGrowth.
Print Assumptions ArithmeticQuarterGrowth.growth.
Print Assumptions ArithmeticQuarterGrowth.quarters.
