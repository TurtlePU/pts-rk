(** One fixed capacity pays for shifting a source-bounded environment and
    adjoining the fresh variable, including the actual Identity/Scope heads. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
  ArithmeticTreeCodes ArithmeticCallBounds ArithmeticExponentLaws ArithmeticNumeralDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticEnvironmentShiftBounds.
Module ArithmeticEnvironmentBuilderBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope
  ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition exponent B:=ArithmeticEnvironmentShiftBounds.exponent B B (ArithmeticEnvironmentShiftBounds.seed B B).
Definition limit B:=Exp (level 8 (exponent B)).
Lemma exponent_rename B f : rename_term f (exponent B)=exponent (rename_term f B).
Proof. unfold exponent;rewrite ArithmeticEnvironmentShiftBounds.exponent_rename,ArithmeticEnvironmentShiftBounds.seed_rename;reflexivity. Qed.
Lemma exponent_subst B s : subst_term s (exponent B)=exponent (subst_term s B).
Proof. unfold exponent;rewrite ArithmeticEnvironmentShiftBounds.exponent_subst,ArithmeticEnvironmentShiftBounds.seed_subst;reflexivity. Qed.
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit;cbn [rename_term];rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma limit_subst B s : subst_term s (limit B)=limit (subst_term s B).
Proof. unfold limit;cbn [subst_term];rewrite level_subst,exponent_subst;reflexivity. Qed.
Definition small G B : derives G (Le (numeral 5) (exponent B)).
Proof. apply ArithmeticShiftEnvelopes.small. Defined.
Definition source_envelope G B x (HX:derives G (Le x B)) : derives G (envelope (exponent B) x).
Proof. apply ArithmeticEnvironmentShiftBounds.input_envelope,ArithmeticEnvironmentShiftBounds.source_field,HX. Defined.
Definition successor_envelope G B n (HN:derives G (Le n B)) : derives G (envelope (exponent B) (Succ n)).
Proof. apply ArithmeticEnvironmentShiftBounds.input_envelope,ArithmeticEnvironmentShiftBounds.source_successor,HN. Defined.
Definition output_envelope G B E F (BE:derives G (Le E B))
  (HF:derives G (envelope (ArithmeticEnvironmentShiftBounds.exponent B B E) F)) : derives G (envelope (exponent B) F).
Proof. eapply ArithmeticEnvironmentShiftBounds.output_envelope;[apply ArithmeticEnvironmentShiftBounds.source_field;exact BE|exact HF]. Defined.
Definition source_capacity G B : derives G (Le B (limit B)).
Proof. eapply transitive;[eapply transitive;[apply extend_right|apply source_envelope,reflexive]|].
  apply ArithmeticExponentLaws.monotone,level_increases. Defined.
Definition shift_capacity G B : derives G (Le (ArithmeticShiftEnvelopes.limit B) (limit B)).
Proof.
  apply ArithmeticExponentLaws.monotone.
  eapply transitive;[apply level_monotone,ArithmeticShiftEnvelopes.monotone|].
  - apply successor_right,ArithmeticEnvironmentShiftBounds.source_field,reflexive.
  - apply ArithmeticEnvironmentShiftBounds.source_field,reflexive.
  - exact (level_increases 4 G (level 4 (exponent B))).
Defined.
Definition environment_capacity G B : derives G (Le (ArithmeticEnvironmentShiftBounds.limit B B) (limit B)).
Proof. apply ArithmeticExponentLaws.monotone;exact (level_increases 3 G (level 5 (exponent B))). Defined.
Definition variable_envelope G B : derives G (envelope (level 1 (exponent B)) (unary TVar (nc 0))).
Proof. apply pair_envelope;apply small_literal;try (cbn;lia);apply small. Defined.
Definition empty_envelope G B : derives G (envelope (level 1 (exponent B)) (atom GEmpty)).
Proof.
  eapply transitive;[apply ArithmeticAdditionOrder.left_monotone|apply ArithmeticContextInsertionBounds.context_tag,small].
  change (derives G (Le (numeral (tag_number GEmpty)) (numeral (tag_number GExtend))));apply ArithmeticNumeralDeductions.order;cbn;lia.
Defined.
Definition extended_envelope G B F (HF:derives G (envelope (exponent B) F)) :
  derives G (envelope (level 3 (exponent B)) (binary GExtend F (unary TVar (nc 0)))).
Proof.
  apply pair_envelope.
  - eapply enlarge;[apply next_increases|apply ArithmeticContextInsertionBounds.context_tag,small].
  - apply pair_envelope;[eapply enlarge;[apply next_increases|exact HF]|apply variable_envelope].
Defined.
Definition identity_head G B n F (HN:derives G (Le n B)) (HF:derives G (envelope (exponent B) F)) :
  derives G (Le (query Identity [Succ n;binary GExtend F (unary TVar (nc 0))]) (limit B)).
Proof.
  eapply transitive;[apply (ArithmeticCallEnvelope.call_bound G (level 3 (exponent B)))|].
  - eapply transitive;[apply small|apply level_increases].
  - split;[eapply enlarge;[apply level_increases|apply successor_envelope;exact HN]|split;[apply extended_envelope;exact HF|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 2 G (level 6 (exponent B))).
Defined.
Definition scope_head G B n F (HN:derives G (Le n B)) (HF:derives G (envelope (exponent B) F)) :
  derives G (Le (query EnvScope [Succ n;Succ n;binary GExtend F (unary TVar (nc 0))]) (limit B)).
Proof.
  eapply transitive;[apply (ArithmeticCallEnvelope.call_bound G (level 3 (exponent B)))|].
  - eapply transitive;[apply small|apply level_increases].
  - split;[eapply enlarge;[apply level_increases|apply successor_envelope;exact HN]|].
    split;[eapply enlarge;[apply level_increases|apply successor_envelope;exact HN]|split;[apply extended_envelope;exact HF|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 1 G (level 7 (exponent B))).
Defined.
Definition natural_zero_head G B : derives G (Le (invoke Natural [Zero;Zero]) (limit B)).
Proof.
  eapply transitive;[apply (ArithmeticCallEnvelope.call_bound G (exponent B))|].
  - apply small.
  - split;[apply source_envelope,zero|split;[apply source_envelope,zero|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 5 G (level 3 (exponent B))).
Defined.
Definition variable_scope_head G B n (HN:derives G (Le n B)) :
  derives G (Le (invoke Scope [Succ n;unary TVar (nc 0)]) (limit B)).
Proof.
  eapply transitive;[apply (ArithmeticCallEnvelope.call_bound G (level 1 (exponent B)))|].
  - eapply transitive;[apply small|apply level_increases].
  - split;[eapply enlarge;[apply next_increases|apply successor_envelope;exact HN]|split;[apply variable_envelope|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 4 G (level 4 (exponent B))).
Defined.
Definition empty_identity_head G B : derives G (Le (query Identity [Zero;atom GEmpty]) (limit B)).
Proof.
  eapply transitive;[apply (ArithmeticCallEnvelope.call_bound G (level 1 (exponent B)))|].
  - eapply transitive;[apply small|apply level_increases].
  - split;[eapply enlarge;[apply next_increases|apply source_envelope,zero]|split;[apply empty_envelope|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 4 G (level 4 (exponent B))).
Defined.
Definition empty_scope_head G B : derives G (Le (query EnvScope [Zero;Zero;atom GEmpty]) (limit B)).
Proof.
  eapply transitive;[apply (ArithmeticCallEnvelope.call_bound G (level 1 (exponent B)))|].
  - eapply transitive;[apply small|apply level_increases].
  - split;[eapply enlarge;[apply next_increases|apply source_envelope,zero]|].
    split;[eapply enlarge;[apply next_increases|apply source_envelope,zero]|split;[apply empty_envelope|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 3 G (level 5 (exponent B))).
Defined.
End ArithmeticEnvironmentBuilderBounds.
Print Assumptions ArithmeticEnvironmentBuilderBounds.shift_capacity.
Print Assumptions ArithmeticEnvironmentBuilderBounds.identity_head.
Print Assumptions ArithmeticEnvironmentBuilderBounds.scope_head.
