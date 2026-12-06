(** Exact elementary bounds for the single-environment constructor heads. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCallSyntax ArithmeticArgumentPruning
  ArithmeticStructuralCallBounds ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticHereditaryProgram.
Module ArithmeticSingleEnvironmentBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition extension B:=binary GExtend B B.
Definition push_head B:=query Push [B;B;B;extension B].
Definition scope_head B:=query EnvScope [B;Succ B;extension B].
Definition limit B:=Add (push_head B) (scope_head B).
Lemma extension_rename B f : rename_term f (extension B)=extension (rename_term f B).
Proof. unfold extension;rewrite binary_rename;reflexivity. Qed.
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit,push_head,scope_head,query;cbn [rename_term];rewrite !invoke_rename;
  cbn [map rename_term];rewrite extension_rename;reflexivity. Qed.
Lemma limit_subst B s : subst_term s (limit B)=limit (subst_term s B).
Proof. reflexivity. Qed.
Definition source_capacity G B : derives G (Le B (limit B)).
Proof. eapply transitive;[exact (call_field G (slot Push) [B;B;B;extension B] 0)|apply extend_right]. Defined.
Definition extension_bound G B E u (HE:derives G (Le E B)) (HU:derives G (Le u B)) :
  derives G (Le (binary GExtend E u) (extension B)).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;assumption]. Defined.
Definition push_bound G B W n u E (HN:derives G (Le n B)) (HU:derives G (Le u B)) (HE:derives G (Le E B))
  (CW:derives G (Le (limit B) W)) : derives G (Le (query Push [Zero;n;u;binary GExtend E u]) W).
Proof.
  eapply transitive;[|exact CW].
  eapply transitive;[|apply extend_right].
  change (derives G (Le (query Push [Zero;n;u;binary GExtend E u]) (push_head B))).
  apply pair_monotone;[apply reflexive|].
  apply pair_monotone;[apply zero|].
  apply pair_monotone;[exact HN|].
  apply pair_monotone;[exact HU|].
  apply pair_monotone;[apply extension_bound;assumption|apply reflexive].
Defined.
Definition scope_bound G B W n u E (HN:derives G (Le n B)) (HU:derives G (Le u B)) (HE:derives G (Le E B))
  (CW:derives G (Le (limit B) W)) : derives G (Le (query EnvScope [n;Succ n;binary GExtend E u]) W).
Proof.
  eapply transitive;[|exact CW].
  eapply transitive;[|apply extend_left].
  change (derives G (Le (query EnvScope [n;Succ n;binary GExtend E u]) (scope_head B))).
  apply pair_monotone;[apply reflexive|].
  apply pair_monotone;[exact HN|].
  apply pair_monotone;[apply successor_monotone;exact HN|].
  apply pair_monotone;[apply extension_bound;assumption|apply reflexive].
Defined.
End ArithmeticSingleEnvironmentBounds.
Print Assumptions ArithmeticSingleEnvironmentBounds.push_bound.
Print Assumptions ArithmeticSingleEnvironmentBounds.scope_bound.
