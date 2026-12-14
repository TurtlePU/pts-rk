(** Lookup reconstruction uses only a cubic tuple of source-bounded fields.
    The output value remains bounded by the original environment carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticStructuralCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticEnvironmentLookupShiftSyntax.
Module ArithmeticEnvironmentLookupShiftConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentLookupShiftSyntax.ArithmeticEnvironmentLookupShiftSyntax.
Definition limit W:=query EnvGet [W;W;W].
Lemma limit_rename W f : rename_term f (limit W)=limit (rename_term f W).
Proof. unfold limit,query;rewrite invoke_rename;reflexivity. Qed.
Lemma limit_subst W s : subst_term s (limit W)=limit (subst_term s W).
Proof. reflexivity. Qed.
Definition head_bound G W Y F i v (BF:derives G (Le F W))
  (BI:derives G (Le i W)) (BV:derives G (Le v W))
  (CY:derives G (Le (limit W) Y)) : derives G (Le (query EnvGet [F;i;v]) Y).
Proof.
  eapply transitive;[|exact CY].
  apply pair_monotone;[apply reflexive|].
  apply pair_monotone;[exact BF|].
  apply pair_monotone;[exact BI|].
  apply pair_monotone;[exact BV|apply reflexive].
Defined.
Definition zero_value G W R d Y U X a v
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (BF:derives G (Le (binary GExtend X v) W))
  (BV:derives G (Le v W))
  (HS:derives G (ArithmeticCheckerFacts.fact R d Shift [Zero;a;v])) :
  derives G (certificate W R d Y U (binary GExtend X v) Zero a).
Proof.
  eapply introduce;[exact BV| |exact HS].
  eapply ArithmeticHereditaryConstructors.get_zero;[exact MT|].
  eapply head_bound;[exact BF|apply zero|exact BV|exact CY].
Defined.
Definition successor_value G W R d Y U X a i u
  (MT:derives G (model Y R d U (Succ Y)))
  (CY:derives G (Le (limit W) Y))
  (BF:derives G (Le (binary GExtend X a) W))
  (BI:derives G (Le (Succ i) W))
  (HP:derives G (certificate W R d Y U X i u)) :
  derives G (certificate W R d Y U (binary GExtend X a) (Succ i) u).
Proof.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ Datatypes.S CY) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S BF) as PF;cbn [rename_formula] in PF;rewrite binary_rename in PF.
  pose proof (renaming _ _ Datatypes.S BI) as PI;cbn [rename_formula rename_term] in PI.
  eapply ex_elim;[exact HP|].
  unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
  eapply introduce;[eapply and_left;apply here| |eapply and_right;eapply and_right;apply here].
  eapply ArithmeticHereditaryConstructors.get_successor;[apply under;exact PT| |].
  - eapply and_left;eapply and_right;apply here.
  - eapply head_bound;[apply under;exact PF|apply under;exact PI|eapply and_left;apply here|apply under;exact PC].
Defined.
End ArithmeticEnvironmentLookupShiftConstruction.
Print Assumptions ArithmeticEnvironmentLookupShiftConstruction.zero_value.
Print Assumptions ArithmeticEnvironmentLookupShiftConstruction.successor_value.
