(** A fixed elementary carrier suffices to prepend a bounded counted head
    path to an actual readback. Every constructor bound is an EA deduction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticNormalizedProgram
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticQuoteSlack.
Module ArithmeticHeadReadbackEnvelope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition exponent B j:=Exp (ArithmeticNumericEnvelopes.ambient (Add B j)).
Definition limit B:=Exp (level 5 (exponent B B)).
Lemma exponent_rename B j f : rename_term f (exponent B j)=exponent (rename_term f B) (rename_term f j).
Proof. unfold exponent,ArithmeticNumericEnvelopes.ambient;cbn [rename_term];rewrite ArithmeticNumericEnvelopes.exponent_rename;reflexivity. Qed.
Lemma exponent_subst B j f : subst_term f (exponent B j)=exponent (subst_term f B) (subst_term f j).
Proof. unfold exponent,ArithmeticNumericEnvelopes.ambient;cbn [subst_term];rewrite ArithmeticNumericEnvelopes.exponent_subst;reflexivity. Qed.
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit;cbn [rename_term];rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma limit_subst B f : subst_term f (limit B)=limit (subst_term f B).
Proof. unfold limit;cbn [subst_term];rewrite level_subst,exponent_subst;reflexivity. Qed.
Definition small G B j : derives G (Le (numeral 6) (exponent B j)).
Proof. apply ArithmeticQuoteSlack.base_small. Defined.
Definition monotone G B i j (HJ:derives G (Le i j)) : derives G (Le (exponent B i) (exponent B j)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,ArithmeticAdditionOrder.right_monotone,HJ. Defined.
Definition input G B j x (HX:derives G (Le x B)) : derives G (envelope (exponent B j) x).
Proof.
 eapply enlarge with (e:=ArithmeticNumericEnvelopes.ambient B).
 - eapply transitive;[apply ArithmeticNumericSlack.ambient_monotone,extend_right|apply forget_successor,ArithmeticExponentLaws.lower].
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HX|apply ArithmeticNumericEnvelopes.value_envelope].
Defined.
Definition cover G B : derives G (Le B (limit B)).
Proof.
 eapply transitive;[apply extend_right|].
 eapply transitive;[exact (input G B B B (reflexive G B))|apply ArithmeticExponentLaws.monotone,level_increases].
Defined.
Definition step G B j w d (HW:derives G (Le w B)) (HD:derives G (envelope (exponent B j) d)) :
 derives G (envelope (exponent B (Succ j)) (binary CConversion w d)).
Proof.
 eapply enlarge with (e:=level 2 (exponent B j)).
 - eapply transitive;[apply next_increases|].
   eapply transitive;[apply ArithmeticQuoteSlack.three_layers|].
   apply ArithmeticExponentLaws.monotone,ArithmeticQuoteSlack.ambient_six_gap.
   eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|apply reflexive].
 - apply pair_envelope.
   + eapply enlarge;[apply next_increases|apply ArithmeticQuoteSlack.literal;[cbn [tag_number];lia|apply small]].
   + apply pair_envelope;[apply input;exact HW|exact HD].
Defined.
Definition head_bound G B j n t d v
 (HJ:derives G (Le j B)) (HN:derives G (Le n B)) (HT:derives G (Le t B)) (HV:derives G (Le v B))
 (HD:derives G (envelope (exponent B j) d)) : derives G (Le (query ReadN [n;t;d;v]) (limit B)).
Proof.
 apply call_bound.
 - eapply transitive;[|apply small]. exact (ArithmeticNumeralDeductions.order 6 5 ltac:(lia) _).
 - split;[apply input;exact HN|split;[apply input;exact HT|split;[|split;[apply input;exact HV|exact tt]]]].
   eapply enlarge;[apply monotone;exact HJ|exact HD].
Defined.
End ArithmeticHeadReadbackEnvelope.
Print Assumptions ArithmeticHeadReadbackEnvelope.step.
Print Assumptions ArithmeticHeadReadbackEnvelope.head_bound.
