(** Construct both original relations for each consecutive-variable list.
    Numeric codes are obtained from actual bounded Natural totality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
  ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeConstructors
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticVariableEnvironmentProgram
  ArithmeticVariableEnvironmentConstructors ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality
  ArithmeticVariableListBounds ArithmeticVariableListSyntax.
Module ArithmeticVariableListConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticVariableListBounds.ArithmeticVariableListBounds ArithmeticVariableListSyntax.ArithmeticVariableListSyntax.
Definition empty G N W R T A i
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HI:derives G (Le i N)) : derives G (certificate N W T A i Zero).
Proof.
  eapply introduce;apply and_intro;[apply empty_envelope|apply and_intro].
  - eapply ArithmeticVariableEnvironmentConstructors.empty;[exact MA|].
    eapply transitive;[apply (variables_head G N i Zero);[exact HI|apply zero|apply empty_envelope]|exact HC].
  - eapply ArithmeticHereditaryConstructors.scope_empty;[exact MT|].
    eapply transitive;[apply scope_head;[apply zero|apply empty_envelope]|exact HC].
Defined.
Definition successor_offset G N i k (HK:derives G (Le (Add i (Succ k)) N)) : derives G (Le (Succ i) N).
Proof.
  eapply transitive;[|exact HK].
  eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|].
  apply successor_monotone,extend_right.
Defined.
Definition tail_interval G N i k (HK:derives G (Le (Add i (Succ k)) N)) : derives G (Le (Add (Succ i) k) N).
Proof.
  eapply left_equality;[|exact HK].
  eapply transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor].
Defined.
Definition extension G N W R T A i k E a
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Add i (Succ k)) N))
  (HE:derives G (entry N W T A (Succ i) k E))
  (HA:derives G (envelope (ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.ambient i) a))
  (HN:derives G (fact R (Succ W) Natural [a;i])) :
  derives G (certificate N W T A i (Succ k)).
Proof.
  pose proof (successor_offset G N i k HK) as SI.
  assert (BI:derives G (Le i N)) by (apply forget_successor;exact SI).
  assert (BK:derives G (Le (Succ k) N)) by (eapply transitive;[apply extend_left|exact HK]).
  assert (EV:derives G (envelope (exponent N (Succ k)) (binary GExtend E (unary TVar a)))) by
    (apply extension_envelope;[eapply and_left;exact HE|eapply variable_envelope;[exact BI|exact HA]]).
  eapply introduce;apply and_intro;[exact EV|apply and_intro].
  - eapply ArithmeticVariableEnvironmentConstructors.extension;[exact MA| |exact HN|].
    + eapply and_left;eapply and_right;exact HE.
    + eapply transitive;[apply (variables_head G N i (Succ k));[exact BI|exact BK|exact EV]|exact HC].
  - eapply ArithmeticHereditaryConstructors.scope_extension;[exact MT| | |].
    + eapply and_right;eapply and_right;exact HE.
    + eapply (ArithmeticScopeConstructors.leaf _ true);[exact MR|exact HN|exact SI|].
      eapply transitive;[eapply variable_scope_head;[exact BI|exact HA]|exact HC].
    + eapply transitive;[apply scope_head;[exact BK|exact EV]|exact HC].
Defined.
Definition from_entry G N W R T A i k E
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Add i (Succ k)) N))
  (HE:derives G (entry N W T A (Succ i) k E)) : derives G (certificate N W T A i (Succ k)).
Proof.
  assert (BI:derives G (Le i N)) by (apply forget_successor;eapply successor_offset;exact HK).
  assert (BC:derives G (Le (ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.head_limit i) W)) by
    (eapply transitive;[apply numeric_capacity;exact BI|exact HC]).
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ S HK) as PK;cbn [rename_formula rename_term] in PK.
  pose proof (renaming _ _ S HE) as PE;rewrite entry_rename in PE;cbn [rename_term] in PE.
  eapply ex_elim;[exact (ArithmeticNaturalTotality.natural_total G W R i MR BC)|].
  unfold shift_formula;rewrite certificate_rename;cbn [rename_term].
  eapply extension;[relax PR|relax PT|relax PA|relax PC|relax PK|relax PE| |].
  - eapply and_left;eapply and_right;apply here.
  - eapply and_right;eapply and_right;apply here.
Defined.
Definition successor G N W R T A i k
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Add i (Succ k)) N))
  (HE:derives G (certificate N W T A (Succ i) k)) : derives G (certificate N W T A i (Succ k)).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ S HK) as PK;cbn [rename_formula rename_term] in PK.
  eapply ex_elim;[exact HE|].
  unfold shift_formula;rewrite certificate_rename;cbn [rename_term].
  eapply from_entry;[relax PR|relax PT|relax PA|relax PC|relax PK|eapply and_right;apply here].
Defined.
End ArithmeticVariableListConstruction.
Print Assumptions ArithmeticVariableListConstruction.extension.
Print Assumptions ArithmeticVariableListConstruction.successor.
