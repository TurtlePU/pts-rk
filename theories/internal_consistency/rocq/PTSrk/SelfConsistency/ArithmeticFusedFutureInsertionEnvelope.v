(** A context may increase after an insertion and beneath retained binders.
    The exponent grows with the retained depth and fits the original root
    enclosure, whose fixed height also covers every shifted annotation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws ArithmeticNumeralDeductions ArithmeticDigitBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticRawExponentBudget ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticOffsetContextData ArithmeticNaturalTotality ArithmeticCallSyntax.
Module ArithmeticFusedFutureInsertionEnvelope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Local Abbreviation six:=(numeral 16).
Local Abbreviation amb:=ArithmeticNumericEnvelopes.ambient.
Local Abbreviation scale:=ArithmeticNumericEnvelopes.exponent.
Local Abbreviation price:=ArithmeticRawExponentBudget.exponent.
Local Abbreviation term_env:=ArithmeticPairEnvelope.envelope.
Definition budget seed:=Add seed six.
Definition band seed k X:=ArithmeticRawExponentBudget.result Zero (budget seed) k X.
Lemma band_ren seed k X g:rename_formula g (band seed k X)=band (rename_term g seed) (rename_term g k) (rename_term g X).
Proof. unfold band,ArithmeticRawExponentBudget.result,budget;rewrite ArithmeticCallEnvelope.envelope_rename,ArithmeticRawExponentBudget.exponent_rename;cbn [rename_term];rewrite ?ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma band_sub seed k X g:subst_formula g (band seed k X)=band (subst_term g seed) (subst_term g k) (subst_term g X).
Proof. unfold band,ArithmeticRawExponentBudget.result,budget;rewrite ArithmeticNaturalTotality.envelope_subst,ArithmeticRawExponentBudget.exponent_subst;cbn [subst_term];rewrite ?ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
(** A future world charges inserted declarations and retained binders in the
    same units. Moving a request to an earlier prefix can increase this bound. *)
Definition widen G seed k l X (order : derives G (Le k l)) (old : derives G (band seed k X)) :
  derives G (band seed l X).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticRawExponentBudget.monotone;exact order|exact old]. Defined.
Definition enter G seed k X (bx:derives G (Le X seed)):derives G (band seed k X).
Proof. apply ArithmeticRawExponentBudget.input;unfold term_env,budget;eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact bx|apply reflexive]|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. Defined.
Definition extend G seed k X A (pre:derives G (band seed k X)) (ann:derives G (term_env (budget seed) A)):derives G (band seed (Succ k) (binary GExtend X A)).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticRawExponentBudget.binary_step|].
 apply pair_envelope;[apply ArithmeticContextInsertionBounds.context_tag,ArithmeticRawExponentBudget.small|].
 apply pair_envelope;[exact pre|apply ArithmeticRawExponentBudget.input;exact ann].
Defined.
Definition double_bound G s:derives G (Le (Add s s) (scale s)).
Proof. eapply left_equality with (s:=Mul (numeral 2) s).
 - eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.successor_left|].
   apply addition;[eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]|apply eq_reflexivity].
 - apply ArithmeticProductComparison.left_monotone;apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition reorder G s:derives G (Eq (Add (budget s) s) (Add (Add s s) six)).
Proof. eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply ArithmeticEquality.transitivity;[apply addition;[apply eq_reflexivity|apply ArithmeticAdditionOrder.commutative]|apply symmetry,ArithmeticAdditionAssociativity.associative]. Defined.
Definition allowance G seed k (credit:derives G (Le (amb k) seed)):derives G (Le (price Zero (budget seed) k) (Exp (amb seed))).
Proof.
 eapply transitive with (t:=Mul (Exp (budget seed)) (Exp (amb (Add Zero k))));[apply ArithmeticProductComparison.left_monotone,ArithmeticExponentLaws.lower|].
 eapply left_equality;[apply ArithmeticExponentLaws.sum|]. apply ArithmeticExponentLaws.monotone.
 eapply transitive with (t:=Add (budget seed) seed);[apply ArithmeticAdditionOrder.monotone;[apply reflexive|]|].
 - eapply left_equality;[apply multiplication;[apply eq_reflexivity|apply successor,symmetry,ArithmeticAdditionOrder.left_zero]|exact credit].
 - eapply left_equality;[apply symmetry,reorder|]. eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
   apply ArithmeticAdditionOrder.monotone;[apply double_bound|apply reflexive].
Defined.
Definition enclose G P D k X (fund:derives G (Le (amb k) (ArithmeticOffsetContextData.seed P))) (h:derives G (band (ArithmeticOffsetContextData.seed P) k X)):derives G (ArithmeticOffsetContextData.enclosed P D X).
Proof. unfold ArithmeticOffsetContextData.enclosed;eapply ArithmeticCallEnvelope.enlarge;[|exact h].
 eapply transitive;[exact (allowance _ _ _ fund)|apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone].
 eapply transitive;[apply ArithmeticOrderDeductions.successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right].
Defined.
End ArithmeticFusedFutureInsertionEnvelope.
Print Assumptions ArithmeticFusedFutureInsertionEnvelope.extend.
Print Assumptions ArithmeticFusedFutureInsertionEnvelope.enclose.
