(** Construct a consecutive-variable shift from the actual shorter result;
    the new numeral, original Shift guard and output Scope are all derived. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
  ArithmeticDigitBounds ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeConstructors
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentConstructors
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticVariableListBounds ArithmeticVariableListSyntax ArithmeticVariableListConstruction
  ArithmeticVariableShiftBounds ArithmeticVariableShiftSyntax.
Module ArithmeticVariableShiftConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticVariableListBounds.ArithmeticVariableListBounds ArithmeticVariableShiftBounds.ArithmeticVariableShiftBounds ArithmeticVariableShiftSyntax.ArithmeticVariableShiftSyntax.
Definition empty G N W R T A i
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HI:derives G (Le (Succ i) N)) :
  derives G (certificate N W T A i Zero (atom GEmpty)).
Proof.
  eapply introduce;apply and_intro;[apply empty_envelope|apply and_intro].
  - apply and_intro;[apply empty_envelope|apply and_intro].
    + eapply ArithmeticVariableEnvironmentConstructors.empty;[exact MA|].
      eapply transitive;[apply (variables_head G N (Succ i) Zero);[exact HI|apply zero|apply empty_envelope]|exact HC].
    + eapply ArithmeticHereditaryConstructors.scope_empty;[exact MT|].
      eapply transitive;[apply scope_head;[apply zero|apply empty_envelope]|exact HC].
  - eapply ArithmeticHereditaryConstructors.shift_empty;[exact MT|].
    eapply transitive;[apply (shift_head G N Zero);[apply zero|apply empty_envelope|apply empty_envelope]|exact HC].
Defined.
Definition node_value G N W R T A i k E F a b
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Add (Succ i) (Succ k)) N))
  (HA:derives G (fact R (Succ W) Natural [a;i]))
  (HB:derives G (fact R (Succ W) Natural [b;Succ i]))
  (HP:derives G (result N W T A (Succ i) k E F)) :
  derives G (certificate N W T A i (Succ k) (binary GExtend E (unary TVar a))).
Proof.
  pose proof (ArithmeticVariableListConstruction.successor_offset G N (Succ i) k HK) as SI.
  assert (BI:derives G (Le (Succ i) N)) by (apply forget_successor;exact SI).
  assert (BK:derives G (Le (Succ k) N)) by (eapply transitive;[apply extend_left|exact HK]).
  pose proof (natural_envelope G N W R i a MR HC (forget_successor G i N BI) HA) as EA.
  pose proof (natural_envelope G N W R (Succ i) b MR HC BI HB) as EB.
  assert (BE:derives G (envelope (exponent N (Succ k)) (binary GExtend E (unary TVar a)))) by
    (apply extension_envelope;[eapply and_left;exact HP|eapply variable_envelope;[apply forget_successor;exact BI|exact EA]]).
  assert (BF:derives G (envelope (exponent N (Succ k)) (binary GExtend F (unary TVar b)))) by
    (apply extension_envelope;[eapply and_left;eapply and_left;eapply and_right;exact HP|eapply variable_envelope;[exact BI|exact EB]]).
  eapply introduce;apply and_intro;[exact BE|apply and_intro].
  - apply and_intro;[exact BF|apply and_intro].
    + eapply ArithmeticVariableEnvironmentConstructors.extension;[exact MA| |exact HB|].
      * eapply and_left;eapply and_right;eapply and_left;eapply and_right;exact HP.
      * eapply transitive;[apply (variables_head G N (Succ i) (Succ k));[exact BI|exact BK|exact BF]|exact HC].
    + eapply ArithmeticHereditaryConstructors.scope_extension;[exact MT| | |].
      * eapply and_right;eapply and_right;eapply and_left;eapply and_right;exact HP.
      * eapply (ArithmeticScopeConstructors.leaf _ true);[exact MR|exact HB|exact SI|].
        eapply transitive;[eapply variable_scope_head;[exact BI|exact EB]|exact HC].
      * eapply transitive;[apply scope_head;[exact BK|exact BF]|exact HC].
  - eapply ArithmeticHereditaryConstructors.shift_extension;[exact MT| | |].
    + eapply and_right;eapply and_right;exact HP.
    + exact (shift_entry G N W R i a b MR HC BI HA HB).
    + eapply transitive;[apply (shift_head G N (Succ k));[exact BK|exact BE|exact BF]|exact HC].
Defined.
Definition from_result G N W R T A i k E F a
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Add (Succ i) (Succ k)) N))
  (HA:derives G (fact R (Succ W) Natural [a;i]))
  (HP:derives G (result N W T A (Succ i) k E F)) :
  derives G (certificate N W T A i (Succ k) (binary GExtend E (unary TVar a))).
Proof.
  assert (BI:derives G (Le (Succ i) N)) by (eapply transitive;[apply extend_right|exact HK]).
  assert (BC:derives G (Le (ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.head_limit (Succ i)) W)) by
    (eapply transitive;[apply numeric_capacity;exact BI|exact HC]).
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ S HK) as PK;cbn [rename_formula rename_term] in PK.
  pose proof (renaming _ _ S HA) as PN;rewrite fact_rename in PN;cbn [map] in PN.
  pose proof (renaming _ _ S HP) as PP;rewrite result_rename in PP;cbn [rename_term] in PP.
  eapply ex_elim;[exact (ArithmeticNaturalTotality.natural_total G W R (Succ i) MR BC)|].
  unfold shift_formula;rewrite certificate_rename;unfold shift_term;rewrite ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.ArithmeticArgumentPruning.unary_rename;cbn [rename_term].
  eapply node_value;[relax PR|relax PT|relax PA|relax PC|relax PK|relax PN|eapply and_right;eapply and_right;apply here|relax PP].
Defined.
Definition from_tail G N W R T A i k E a
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Add (Succ i) (Succ k)) N))
  (HA:derives G (fact R (Succ W) Natural [a;i]))
  (HP:derives G (certificate N W T A (Succ i) k E)) :
  derives G (certificate N W T A i (Succ k) (binary GExtend E (unary TVar a))).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ S HK) as PK;cbn [rename_formula rename_term] in PK.
  pose proof (renaming _ _ S HA) as PN;rewrite fact_rename in PN;cbn [map] in PN.
  eapply ex_elim;[exact HP|].
  unfold shift_formula;rewrite certificate_rename;unfold shift_term;rewrite ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.ArithmeticArgumentPruning.unary_rename;cbn [rename_term].
  eapply from_result;[relax PR|relax PT|relax PA|relax PC|relax PK|relax PN|eapply and_right;apply here].
Defined.
End ArithmeticVariableShiftConstruction.
Print Assumptions ArithmeticVariableShiftConstruction.node_value.
Print Assumptions ArithmeticVariableShiftConstruction.from_tail.
