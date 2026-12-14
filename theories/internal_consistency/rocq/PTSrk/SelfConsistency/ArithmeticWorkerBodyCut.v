(** The supplied half-height pays the whole rank reserve of an actual
    Bottom proof. The Binary payload length l has one fewer position than
    the native bitlength L. The initial cursor also absorbs the native seed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
  ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws
  ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticNumeralDeductions ArithmeticNumeralExponent
  ArithmeticAdditionCancellation ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBottomContexts
  ArithmeticTowerFixedIteration ArithmeticHalvingDeductions ArithmeticCutCubicHeight ArithmeticBottomBinarySize ArithmeticBinaryLength
  ArithmeticWorkerBodyReserve WorkerBodySourcePackets NormalizedSourceAssembly NormalizedSyntaxAssembly.
Module ArithmeticWorkerBodyCut.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBottomContexts.ArithmeticBottomContexts ArithmeticWorkerBodyReserve.ArithmeticWorkerBodyReserve.
Definition coefficient k:=Exp (numeral k).
Definition scale k L:=Mul (coefficient k) L.
Definition grade L:=Succ (Add L L).
Definition cursor L:=scale 11 (Mul L L).

(** Match the original native packet bound after converting tower seed
    2L+129 to the common base 2. *)
Lemma packet_start L : 1<=L ->
  WorkerBodySourcePackets.WorkerBodySourcePackets.height L+WorkerBodySourcePackets.WorkerBodySourcePackets.grade L+126<=2048*L*L.
Proof. unfold WorkerBodySourcePackets.WorkerBodySourcePackets.height,WorkerBodySourcePackets.WorkerBodySourcePackets.grade,
 NormalizedSourceAssembly.NormalizedSourceAssembly.initial_binary_height,NormalizedSourceAssembly.NormalizedSourceAssembly.initial_height,
 NormalizedSourceAssembly.NormalizedSourceAssembly.context_stride,NormalizedSyntaxAssembly.NormalizedSyntaxAssembly.stride;intro H;nia. Qed.
Definition two_times G x : derives G (Eq (Add x x) (Mul (numeral 2) x)).
Proof.
 eapply transitivity;[|apply symmetry,ArithmeticMultiplicationLaws.successor_left].
 apply addition_left,symmetry;eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]. Defined.
Definition double_scale G k x : derives G (Eq (Add (scale k x) (scale k x)) (scale (S k) x)).
Proof. unfold scale,coefficient;eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.distribute_left|].
 apply multiplication_left,symmetry;apply arithmetic,exponent_successor. Defined.
Definition scale_order G a b x (K:a<=b) : derives G (Le (scale a x) (scale b x)).
Proof. apply ArithmeticProductComparison.left_monotone,ArithmeticExponentLaws.monotone;apply ArithmeticNumeralDeductions.order;exact K. Defined.
Definition combine G a b x y : derives G (Eq (Mul (scale a x) (scale b y)) (scale (a+b) (Mul x y))).
Proof.
 unfold scale,coefficient;eapply transitivity;[apply ArithmeticMultiplicationLaws.associative|].
 eapply transitivity;[apply multiplication_right,symmetry,ArithmeticMultiplicationLaws.associative|].
 eapply transitivity;[apply multiplication_right,multiplication_left,ArithmeticMultiplicationLaws.commutative|].
 eapply transitivity;[apply multiplication_right,ArithmeticMultiplicationLaws.associative|].
 eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.associative|].
 apply multiplication_left;eapply transitivity;[apply symmetry,ArithmeticExponentLaws.sum|apply exponential,ArithmeticNumeralDeductions.add]. Defined.
Definition grade_bound G L (positive:derives G (Le (numeral 1) L)) : derives G (Le (grade L) (scale 2 L)).
Proof.
 unfold grade;eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 eapply right_equality;[apply double_scale|].
 assert (twice:derives G (Eq (Add L L) (scale 1 L))).
 { eapply transitivity;[apply two_times|apply multiplication_left,symmetry,ArithmeticNumeralExponent.power]. }
 apply ArithmeticAdditionOrder.monotone.
 - eapply right_equality;[exact twice|apply reflexive].
 - eapply right_equality;[exact twice|]. eapply ArithmeticOrderDeductions.transitive;[exact positive|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition stride_bound G L (large:derives G (Le (numeral 64) L)) : derives G (Le (stride (grade L)) (scale 4 L)).
Proof.
 pose proof (ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticNumeralDeductions.order 64 1 ltac:(lia) G) large) as positive.
 pose proof (grade_bound G L positive) as gr.
 unfold stride;eapply right_equality;[apply double_scale|];apply ArithmeticAdditionOrder.monotone.
 - eapply right_equality;[apply double_scale|apply ArithmeticAdditionOrder.monotone;exact gr].
 - eapply ArithmeticOrderDeductions.transitive with (t:=scale 3 (numeral 64));[|apply ArithmeticMultiplicationOrder.right_monotone;exact large].
   eapply right_equality;[apply symmetry,multiplication_left,ArithmeticNumeralExponent.power|].
   eapply right_equality;[apply symmetry,ArithmeticNumeralDeductions.multiply|].
   apply ArithmeticNumeralDeductions.order;change (313<=512);lia. Defined.
Definition in_leading G l (large:derives G (Le (numeral 64) l)) :
 derives G (Le (room (grade (Succ l)) (cursor (Succ l)) (grade (Succ l))) (scale 11 (ArithmeticCutCubicHeight.cube (Succ l)))).
Proof.
 pose (L:=Succ l).
 pose proof (successor_right _ _ _ large) as largeL;fold L in largeL.
 pose proof (ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticNumeralDeductions.order 64 1 ltac:(lia) G) largeL) as pos.
 pose proof (ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticNumeralDeductions.order 64 2 ltac:(lia) G) largeL) as two.
 assert (drop:derives G (Le (Mul (stride (grade L)) (grade L)) (cursor L))).
 { eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticProductComparison.monotone;[exact (stride_bound G L largeL)|exact (grade_bound G L pos)]|].
   eapply left_equality;[apply symmetry,combine|];apply scale_order;lia. }
 unfold room;fold L;eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticAdditionOrder.right_monotone;exact drop|].
 eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_right|].
 apply ArithmeticMultiplicationOrder.right_monotone;eapply left_equality;[apply symmetry,two_times|].
 apply ArithmeticProductComparison.left_monotone;exact two.
Defined.

Definition in_cubic G l (large:derives G (Le (numeral 64) l)) :
 derives G (Le (room (grade (Succ l)) (cursor (Succ l)) (grade (Succ l))) (ArithmeticCutCubicHeight.height l)).
Proof. eapply ArithmeticOrderDeductions.transitive;[apply in_leading;exact large|apply ArithmeticAdditionCancellation.extend_right]. Defined.

Definition headroom G l (large:derives G (Le (numeral 64) l)) :
 derives G (Le (ArithmeticTowerFixedIteration.advance 90 (room (grade (Succ l)) (cursor (Succ l)) (grade (Succ l))))
 (ArithmeticCutCubicHeight.height l)).
Proof.
 eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 apply ArithmeticAdditionOrder.monotone;[apply in_leading;exact large|].
 eapply ArithmeticOrderDeductions.transitive with (t:=Exp (numeral 7)).
 - eapply right_equality;[apply symmetry,ArithmeticNumeralExponent.power|apply ArithmeticNumeralDeductions.order;change (90<=128);lia].
 - apply ArithmeticExponentLaws.monotone,ArithmeticNumeralDeductions.order;lia.
Defined.
Definition supplied G l p h (large:derives G (Le (numeral 64) l)) (bits:derives G (Le (Exp l) p))
 (half:derives G (ArithmeticHalvingDeductions.half p h)) :
 derives G (Le (room (grade (Succ l)) (cursor (Succ l)) (grade (Succ l))) h).
Proof. eapply ArithmeticOrderDeductions.transitive;[exact (in_cubic G l large)|exact (ArithmeticCutCubicHeight.below_half G l p h large bits half)]. Defined.
Definition bottom G V T t r cs p l h (model:derives G (ArithmeticCheckerFacts.model V T (Succ V)))
 (word:derives G (fact T (Succ V) Binary [pair_term (tj (nc 0) (atom StructuralCodes.GEmpty) t bottom) (pair_term r cs);p;l]))
 (half:derives G (ArithmeticHalvingDeductions.half p h)) :
 derives G (Le (room (grade (Succ l)) (cursor (Succ l)) (grade (Succ l))) h).
Proof.
 eapply supplied;[eapply ArithmeticOrderDeductions.transitive;[apply (ArithmeticNumeralDeductions.order 76 64);lia|
 exact (ArithmeticBottomBinarySize.bottom_size G V T t r cs p l model word)]|
 eapply and_right;exact (ArithmeticBinaryLength.binary_lower G V T _ p l model word)|exact half]. Defined.
End ArithmeticWorkerBodyCut.
Print Assumptions ArithmeticWorkerBodyCut.packet_start.
Print Assumptions ArithmeticWorkerBodyCut.headroom.
Print Assumptions ArithmeticWorkerBodyCut.in_cubic.
Print Assumptions ArithmeticWorkerBodyCut.bottom.
