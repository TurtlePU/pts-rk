(** Fixed polynomial logarithms pay for beta roots and their constructor
    heads. No destination carrier occurs in the root data bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticQuoteSlack ArithmeticPolynomialShiftEnvelope
 ArithmeticIdentityLogarithmicBounds ArithmeticSingleEnvironmentBounds ArithmeticHereditaryProgram.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds.
Module ArithmeticBetaRootResources.
Import ArithmeticCallBounds.ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition pad b:=Add (numeral 5) b.
Definition exponent e L:=Add (Succ (pad (ArithmeticIdentityLogarithmicBounds.logarithm L))) e.
Definition data L Z:=Add (Exp (ArithmeticIdentityLogarithmicBounds.logarithm L)) Z.
Lemma exponent_rename e L f : rename_term f (exponent e L)=exponent (rename_term f e) (rename_term f L).
Proof. unfold exponent,pad;cbn [rename_term];rewrite ArithmeticIdentityLogarithmicBounds.logarithm_rename;reflexivity. Qed.
Lemma data_rename L Z f : rename_term f (data L Z)=data (rename_term f L) (rename_term f Z).
Proof. unfold data;cbn [rename_term];rewrite ArithmeticIdentityLogarithmicBounds.logarithm_rename;reflexivity. Qed.
Lemma exponent_subst e L f : subst_term f (exponent e L)=exponent (subst_term f e) (subst_term f L).
Proof. unfold exponent,pad;cbn [subst_term];rewrite ArithmeticIdentityLogarithmicBounds.logarithm_subst;reflexivity. Qed.
Lemma data_subst L Z f : subst_term f (data L Z)=data (subst_term f L) (subst_term f Z).
Proof. unfold data;cbn [subst_term];rewrite ArithmeticIdentityLogarithmicBounds.logarithm_subst;reflexivity. Qed.
Definition exponential_envelope G b : derives G (envelope (Succ (pad b)) (Exp b)).
Proof.
 eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
 apply ArithmeticAdditionOrder.monotone.
 - apply ArithmeticExponentLaws.monotone,extend_left.
 - eapply transitive with (t:=Add (numeral 16) (numeral 16));[apply extend_right|].
   apply small_literal;[lia|apply extend_right].
Defined.
Definition small G e L : derives G (Le (numeral 6) (exponent e L)).
Proof.
 eapply transitive;[apply successor_monotone;apply (extend_right G (numeral 5) (ArithmeticIdentityLogarithmicBounds.logarithm L))|apply extend_right].
Defined.
Definition data_envelope G e L Z (HZ:derives G (envelope e Z)) :
 derives G (envelope (next (exponent e L)) (data L Z)).
Proof.
 apply ArithmeticPolynomialShiftEnvelope.sum.
 - eapply enlarge;[apply extend_right|apply exponential_envelope].
 - eapply enlarge;[apply extend_left|exact HZ].
Defined.
Definition root_envelope G e L Z (HZ:derives G (envelope e Z)) :
 derives G (envelope (level 3 (exponent e L)) (ArithmeticSingleEnvironmentBounds.extension (data L Z))).
Proof.
 unfold ArithmeticSingleEnvironmentBounds.extension,binary,unary;apply pair_envelope.
 - apply ArithmeticQuoteSlack.literal;[cbn [tag_number];lia|eapply transitive;
   [exact (small G e L)|exact (level_increases 2 G (exponent e L))]].
 - apply pair_envelope;apply data_envelope;exact HZ.
Defined.
Definition witness_envelope G e L Z E (HZ:derives G (envelope e Z))
 (HE:derives G (Le E (ArithmeticSingleEnvironmentBounds.extension (data L Z)))) :
 derives G (envelope (level 3 (exponent e L)) E).
Proof. eapply ArithmeticPolynomialShiftEnvelope.below;[exact HE|apply root_envelope;exact HZ]. Defined.
Definition worker_envelope G e L Z (HZ:derives G (envelope e Z)) :
 derives G (envelope (level 9 (exponent e L)) (ArithmeticSingleEnvironmentBounds.limit (data L Z))).
Proof.
 pose proof (data_envelope G e L Z HZ) as DC.
 pose proof (root_envelope G e L Z HZ) as DE.
 assert (DC3:derives G (envelope (level 3 (exponent e L)) (data L Z))) by
 (eapply enlarge;[apply (level_increases 2)|exact DC]).
 assert (SM:derives G (Le (numeral 5) (level 3 (exponent e L)))) by
 (eapply transitive;[apply forget_successor;exact (small G e L)|exact (level_increases 3 G (exponent e L))]).
 unfold ArithmeticSingleEnvironmentBounds.limit;apply ArithmeticPolynomialShiftEnvelope.sum.
 - change (derives G (envelope (level 5 (level 3 (exponent e L)))
  (ArithmeticSingleEnvironmentBounds.push_head (data L Z)))).
   apply call_envelope;[exact SM|exact (DC3,(DC3,(DC3,(DE,tt))))].
 - eapply enlarge;[apply next_increases|].
   change (derives G (envelope (level 4 (level 3 (exponent e L)))
    (ArithmeticSingleEnvironmentBounds.scope_head (data L Z)))).
   apply call_envelope;[exact SM|split;[exact DC3|split;[|exact (DE,tt)]]].
   eapply enlarge;[apply next_increases|apply ArithmeticPolynomialShiftEnvelope.successor;exact DC].
Defined.
Definition worker_bound G e L Z (HZ:derives G (envelope e Z)) :
 derives G (Le (ArithmeticSingleEnvironmentBounds.limit (data L Z)) (Exp (level 9 (exponent e L)))).
Proof.
 eapply transitive with (t:=Add (ArithmeticSingleEnvironmentBounds.limit (data L Z)) (numeral 16));
 [apply extend_right|apply worker_envelope;exact HZ].
Defined.
End ArithmeticBetaRootResources.
Print Assumptions ArithmeticBetaRootResources.witness_envelope.
Print Assumptions ArithmeticBetaRootResources.worker_bound.
