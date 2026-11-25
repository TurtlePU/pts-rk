(** Initialize the zero-worker profile from a captured environment's
    logarithmic envelope. Charging its full code as a fresh entry bound
    would add an unnecessary exponent before every body call. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws
 ArithmeticNumericEnvelopes ArithmeticVariableListBounds ArithmeticShiftEnvelopes ArithmeticCallEnvelope ArithmeticCallBounds
 ArithmeticEnvironmentLiftBudget ArithmeticFusedZeroBinderBudget ArithmeticFusedClosureBudget ArithmeticFusedRankOneReplaySyntax
 ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws
 ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentialSlack ArithmeticRawExponentBudget ArithmeticPairEnvelope ArithmeticNumericSlack
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedZeroReplayReserve ArithmeticFusedZeroReentry ArithmeticFusedRankOneResetReplay ArithmeticFusedZeroSelection
 ArithmeticUniformRawReplacement ArithmeticJointApplicationBounds ArithmeticRawNormalRecoverySyntax ArithmeticHereditaryNormalSetup.
Module ArithmeticFusedClosureBinderBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Definition entry m:=ArithmeticVariableListBounds.exponent (val m) m.
Definition input G m:derives G (Le m (entry m)).
Proof.
 unfold entry,ArithmeticVariableListBounds.exponent,ArithmeticShiftEnvelopes.exponent.
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply transitive;[apply ArithmeticOrderDeductions.successor_right,reflexive|apply ArithmeticNumericEnvelopes.scale_lower].
Defined.
Definition scaled_power c:forall G e,derives G (Le (Mul (numeral c) (Exp e)) (Exp (Add e (numeral c)))).
Proof.
 induction c as [|c IH];intros G e.
 - eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.zero_left|apply zero].
 - eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.successor_left|].
   eapply right_equality.
   + apply symmetry;eapply transitivity;[apply exponential;apply arithmetic,addition_successor|apply arithmetic,exponent_successor].
   + apply ArithmeticAdditionOrder.monotone;[exact (IH G e)|apply ArithmeticExponentLaws.monotone,ArithmeticAdditionCancellation.extend_right].
Defined.
Definition successor_constant G e c d (HD:S c<=d):
 derives G (Le (Add (Succ e) (numeral c)) (Add e (numeral d))).
Proof.
 assert (eq:derives G (Eq (Add e (numeral (S c))) (Add (Succ e) (numeral c)))).
 { eapply transitivity;[apply arithmetic,addition_successor|].
   eapply transitivity;[apply successor,ArithmeticAdditionOrder.commutative|].
   eapply transitivity;[apply symmetry;apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.commutative]. }
 eapply left_equality;[exact eq|apply ArithmeticAdditionOrder.right_monotone,ArithmeticNumeralDeductions.order;exact HD].
Defined.
Definition ambient_power G e:derives G (Le (Succ (ArithmeticNumericEnvelopes.ambient (Exp e))) (Exp (Add e (numeral 32)))).
Proof.
 eapply transitive with (t:=Mul (numeral 17) (Succ (Exp e))).
 - eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
   eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.successor_left|].
   apply ArithmeticAdditionOrder.right_monotone,successor_monotone,zero.
 - eapply transitive;[apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticExponentialSlack.exponential_step|].
   eapply transitive;[exact (scaled_power 17 G (Succ e))|].
   apply ArithmeticExponentLaws.monotone,successor_constant;lia.
Defined.
Definition ambient_sum G x y:derives G (Eq (Add (ArithmeticNumericEnvelopes.ambient x) (ArithmeticNumericEnvelopes.ambient y))
 (ArithmeticNumericEnvelopes.ambient (Add (Succ x) y))).
Proof.
 unfold ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent.
 eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
 apply multiplication_right;apply arithmetic,addition_successor.
Defined.
Definition argument_slack G m h (HH:derives G (Le h m)):
 derives G (Le (Add m (Add (numeral 3) (Add h h))) (val m)).
Proof.
 assert (EQ:derives G (Eq (Add m (Add (numeral 3) (Add m m))) (Add (Add m m) (Add m (numeral 3))))).
 { eapply transitivity;[apply addition_right,ArithmeticPairEnvelope.swap_front|].
   eapply transitivity;[apply addition_right,addition_right,ArithmeticAdditionOrder.commutative|].
   apply symmetry,ArithmeticAdditionAssociativity.associative. }
 assert (HP:derives G (Le (Add m (numeral 3))
  (Exp (ArithmeticEnvironmentLiftBudget.budget (ArithmeticNumericEnvelopes.ambient m) m)))).
 { eapply transitive with (t:=Add m (numeral 16));[apply ArithmeticAdditionOrder.right_monotone,ArithmeticNumeralDeductions.order;lia|].
   eapply transitive;[apply ArithmeticNumericEnvelopes.ambient_lower|].
   eapply transitive;[apply ArithmeticRawExponentBudget.input_lower|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. }
 eapply transitive with (t:=Add m (Add (numeral 3) (Add m m))).
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.monotone;exact HH.
 - eapply left_equality;[apply symmetry;exact EQ|].
   eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact HP|].
   change (derives G (Le (ArithmeticFusedRankOneReplaySyntax.visible m) (val m))).
   apply ArithmeticAdditionCancellation.extend_right.
Defined.
Definition exponent_slack G V m h (HH:derives G (Le (Add m (Add (numeral 3) (Add h h))) V)):
 derives G (Le
 (Add (Add (ArithmeticNumericEnvelopes.ambient (Add (Succ V) m)) (numeral 32))
  (ArithmeticNumericEnvelopes.ambient (Add Zero (Add h h))))
 (ArithmeticNumericEnvelopes.ambient (Add (Succ V) V))).
Proof.
 set (A:=Add (Succ V) m).
 assert (two:derives G (Eq (ArithmeticNumericEnvelopes.ambient (numeral 1)) (numeral 32))) by
 (exact (ArithmeticNumeralDeductions.multiply 16 2 G)).
 eapply left_equality.
 - eapply addition_left;eapply addition_right;exact two.
 - eapply left_equality;[apply addition_left,ArithmeticEquality.symmetry,ambient_sum|].
   eapply left_equality;[apply symmetry,ambient_sum|].
   apply ArithmeticNumericSlack.ambient_monotone.
   eapply left_equality;[apply addition_left;apply arithmetic,addition_successor|].
   eapply left_equality;[apply addition_right;apply symmetry,ArithmeticAdditionOrder.left_zero|].
   eapply transitive.
   + apply ArithmeticAdditionOrder.left_monotone;exact (successor_constant G A 2 3 ltac:(lia)).
   + unfold A.
     eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
     eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
     apply ArithmeticAdditionOrder.right_monotone;exact HH.
Defined.
Definition profile_index G m q k n E (BQ:derives G (Le q m))
 (BK:derives G (Le k m)) (BN:derives G (Le n m))
 (HE:derives G (ArithmeticFusedClosureBudget.stored (val m) q E)):
 derives G (ArithmeticFusedZeroBinderBudget.profile (entry m) Zero n k E).
Proof.
 apply and_intro;[eapply transitive;[exact BN|eapply transitive;[apply input|apply ArithmeticAdditionCancellation.extend_right]]|].
 apply and_intro;[eapply transitive;[exact BK|eapply transitive;[apply input|apply ArithmeticAdditionCancellation.extend_right]]|].
 apply ArithmeticEnvironmentLiftBudget.initial.
 eapply enlarge;[|exact HE].
 eapply transitive;[exact (ArithmeticVariableListBounds.monotone _ (val m) q m BQ)|].
 eapply transitive;[apply ArithmeticOrderDeductions.successor_right,reflexive|apply ArithmeticNumericEnvelopes.scale_lower].
Defined.
Definition profile G m k n E (BK:derives G (Le k m)) (BN:derives G (Le n m))
 (HE:derives G (ArithmeticFusedClosureBudget.stored (val m) k E)):
 derives G (ArithmeticFusedZeroBinderBudget.profile (entry m) Zero n k E).
Proof. exact (profile_index G m k k n E BK BK BN HE). Defined.
Definition lift_bound G m h (HH:derives G (Le h m)):
 derives G (Le (ArithmeticEnvironmentLiftBudget.budget (ArithmeticNumericEnvelopes.ambient (entry m)) h)
 (ArithmeticVariableListBounds.exponent (val m) (val m))).
Proof.
 set (A:=Add (Succ (val m)) m).
 set (B:=ArithmeticNumericEnvelopes.ambient A).
 change (derives G (Le (Mul (Succ (ArithmeticNumericEnvelopes.ambient (Exp B)))
  (Exp (ArithmeticNumericEnvelopes.ambient (Add Zero (Add h h)))))
  (Exp (ArithmeticNumericEnvelopes.ambient (Add (Succ (val m)) (val m)))))).
 eapply transitive with (t:=Mul (Exp (Add B (numeral 32)))
  (Exp (ArithmeticNumericEnvelopes.ambient (Add Zero (Add h h))))).
 - apply ArithmeticProductComparison.left_monotone,ambient_power.
 - eapply left_equality;[apply ArithmeticExponentLaws.sum|].
   apply ArithmeticExponentLaws.monotone.
   exact (exponent_slack G (val m) m h (argument_slack G m h HH)).
Defined.
Definition data_bound G m h (HH:derives G (Le h m)):
 derives G (Le (ArithmeticFusedZeroBinderBudget.data (entry m) h) (ArithmeticVariableListBounds.limit (val m))).
Proof.
 set (X:=ArithmeticVariableListBounds.exponent (val m) (val m)).
 assert (MX:derives G (Le (entry m) X)) by
 (apply ArithmeticVariableListBounds.monotone,ArithmeticFusedAtomicAppendBudget.sibling).
 assert (ME:derives G (Le (entry m) (Exp X))) by
 (eapply transitive;[exact MX|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]).
 assert (HE:derives G (Le h (Exp X))) by
 (eapply transitive;[exact HH|eapply transitive;[apply input|exact ME]]).
 eapply transitive with (t:=Exp (Succ (Succ X))).
 - unfold ArithmeticFusedZeroBinderBudget.data.
   eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
   apply ArithmeticAdditionOrder.monotone.
   + eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
     apply ArithmeticAdditionOrder.monotone;[exact ME|exact HE].
   + apply ArithmeticExponentLaws.monotone.
     eapply transitive;[exact (lift_bound G m h HH)|apply successor_right,reflexive].
 - apply ArithmeticExponentLaws.monotone.
   eapply transitive with (t:=level 2 X).
   + eapply transitive;[apply successor_monotone,ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right].
   + change (derives G (Le (level 2 X) (level 4 (level 2 X))));apply level_increases.
Defined.
Definition within G m h (HH:derives G (Le h m)):
 derives G (Le (ArithmeticFusedZeroBinderBudget.data (entry m) h) (ArithmeticFusedAtomicAppendBudget.budget m)).
Proof. eapply transitive;[exact (data_bound G m h HH)|apply ArithmeticFusedClosureBudget.list_bound]. Defined.
Definition reserve G S N m h (HH:derives G (Le h m))
 (R:derives G (ArithmeticFusedRankOneReplaySyntax.room S N m)):
 derives G (ArithmeticFusedZeroReentry.reserve N (ArithmeticFusedZeroBinderBudget.data (entry m) h)).
Proof.
 Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in field T].
 assert (BS:derives G (Le (ArithmeticFusedRankOneReplaySyntax.cost m) (ArithmeticHereditaryNormalSetup.syntax_bound N))) by
 (field R).
 assert (BW:derives G (Le (ArithmeticFusedRankOneReplaySyntax.cost m) (ArithmeticHereditaryNormalSetup.worker_bound N))) by
 (field R).
 assert (BN:derives G (Le (ArithmeticFusedRankOneReplaySyntax.cost m) (ArithmeticHereditaryNormalSetup.normal_bound N))) by
 (field R).
 Local Ltac component H:=eapply transitive;[|exact H];eapply transitive;[|apply ArithmeticFusedZeroReplayReserve.reset_component];
  unfold ArithmeticFusedRankOneResetReplay.cost,ArithmeticFusedRankOneResetReplay.value;ArithmeticFusedZeroSelection.pick.
 unfold ArithmeticFusedZeroReentry.reserve;apply and_intro;[|apply and_intro].
 - eapply transitive;[apply ArithmeticFusedZeroReplayReserve.raw_monotone;exact (within G m h HH)|component BS].
 - eapply transitive;[apply ArithmeticFusedZeroReplayReserve.worker_monotone;exact (within G m h HH)|component BW].
 - eapply transitive;[apply ArithmeticFusedZeroReplayReserve.normal_monotone;exact (within G m h HH)|component BN].
Defined.
End ArithmeticFusedClosureBinderBudget.
Print Assumptions ArithmeticFusedClosureBinderBudget.profile.
Print Assumptions ArithmeticFusedClosureBinderBudget.within.
Print Assumptions ArithmeticFusedClosureBinderBudget.reserve.
Print Assumptions ArithmeticFusedClosureBinderBudget.profile_index.
