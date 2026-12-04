(** A polynomial query carrier for an entire application-lifted head path.
    Original path fields, weak witnesses and the scoped argument all fit the
    same field envelope, independent of the number of head steps. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax
 ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram ArithmeticStandardBounds ArithmeticHeadApplicationParameters.
Module ArithmeticHeadApplicationBounds.
Import ListNotations StructuralCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticPairDeductions.ArithmeticPairDeductions
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHeadApplicationParameters.ArithmeticHeadApplicationParameters.
Definition base P:=Add (Add (path_bound P) (base_bound P)) (source_bound P).
Definition application t x:=binary TApp t x.
Definition witness w:=unary SAppLeft w.
Definition fields P:=Add (application (base P) (base P)) (witness (base P)).
Definition limit P:=ArithmeticStandardBounds.limit (fields P).
Lemma base_rename P f : rename_term f (base P)=base (rename_parameters f P).
Proof. unfold base;cbn [rename_term];reflexivity. Qed.
Lemma base_subst P f : subst_term f (base P)=base (subst_parameters f P).
Proof. unfold base;cbn [subst_term];reflexivity. Qed.
Lemma application_rename t x f : rename_term f (application t x)=application (rename_term f t) (rename_term f x).
Proof. unfold application;cbn [rename_term];rewrite binary_rename;reflexivity. Qed.
Lemma application_subst t x f : subst_term f (application t x)=application (subst_term f t) (subst_term f x).
Proof. unfold application;cbn [subst_term];reflexivity. Qed.
Lemma witness_rename w f : rename_term f (witness w)=witness (rename_term f w).
Proof. unfold witness;cbn [rename_term];rewrite unary_rename;reflexivity. Qed.
Lemma witness_subst w f : subst_term f (witness w)=witness (subst_term f w).
Proof. unfold witness;cbn [subst_term];reflexivity. Qed.
Lemma fields_rename P f : rename_term f (fields P)=fields (rename_parameters f P).
Proof. unfold fields;cbn [rename_term];rewrite application_rename,witness_rename,!base_rename;reflexivity. Qed.
Lemma fields_subst P f : subst_term f (fields P)=fields (subst_parameters f P).
Proof. unfold fields;cbn [subst_term];rewrite application_subst,witness_subst,!base_subst;reflexivity. Qed.
Lemma limit_rename P f : rename_term f (limit P)=limit (rename_parameters f P).
Proof. unfold limit;cbn [rename_term];rewrite ArithmeticStandardBounds.limit_rename,fields_rename;reflexivity. Qed.
Lemma limit_subst P f : subst_term f (limit P)=limit (subst_parameters f P).
Proof. unfold limit;cbn [subst_term];rewrite ArithmeticStandardBounds.limit_subst,fields_subst;reflexivity. Qed.
Definition path_cover G P : derives G (Le (path_bound P) (base P)).
Proof. unfold base;eapply transitive;apply extend_right. Defined.
Definition syntax_cover G P : derives G (Le (base_bound P) (base P)).
Proof. unfold base;eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply extend_right]. Defined.
Definition normal_cover G P : derives G (Le (source_bound P) (base P)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition base_cover G P : derives G (Le (base P) (fields P)).
Proof. eapply transitive;[apply forget_successor,ArithmeticBinaryConstructors.first_bound|apply extend_right]. Defined.
Definition fields_cover G P : derives G (Le (fields P) (limit P)).
Proof. apply ArithmeticStandardBounds.source_cover,reflexive. Defined.
Definition normal_increase G P : derives G (Le (source_bound P) (limit P)).
Proof. eapply transitive;[apply normal_cover|eapply transitive;[apply base_cover|apply fields_cover]]. Defined.
Definition application_bound G P t x (BT:derives G (Le t (base P))) (BX:derives G (Le x (base P))) :
 derives G (Le (application t x) (fields P)).
Proof. eapply transitive with (t:=application (base P) (base P));[unfold application,binary,unary;apply pair_monotone;[apply reflexive|apply pair_monotone;assumption]|apply extend_right]. Defined.
Definition witness_bound G P w (BW:derives G (Le w (base P))) : derives G (Le (witness w) (fields P)).
Proof. eapply transitive with (t:=witness (base P));[unfold witness,unary;apply pair_monotone;[apply reflexive|exact BW]|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition query_bound G P n t j u x (BN:derives G (Le n (base P))) (BT:derives G (Le t (base P)))
 (BJ:derives G (Le j (base P))) (BU:derives G (Le u (base P))) (BX:derives G (Le x (base P))) :
 derives G (Le (ArithmeticHeadPathProgram.query n (application t x) j (application u x)) (limit P)).
Proof. eapply ArithmeticStandardBounds.head_bound;[apply reflexive| |apply application_bound;assumption| |apply application_bound;assumption].
 all:eapply transitive;[eassumption|apply base_cover]. Defined.
Definition weak_query_bound G P n t w u x (BN:derives G (Le n (base P))) (BT:derives G (Le t (base P)))
 (BW:derives G (Le w (base P))) (BU:derives G (Le u (base P))) (BX:derives G (Le x (base P))) :
 derives G (Le (invoke Context [n;application t x;witness w;application u x]) (limit P)).
Proof. eapply ArithmeticStandardBounds.head_bound;[apply reflexive|eapply transitive;[exact BN|apply base_cover]|
 apply application_bound;assumption|apply witness_bound;exact BW|apply application_bound;assumption]. Defined.
End ArithmeticHeadApplicationBounds.
Print Assumptions ArithmeticHeadApplicationBounds.query_bound.
Print Assumptions ArithmeticHeadApplicationBounds.weak_query_bound.
