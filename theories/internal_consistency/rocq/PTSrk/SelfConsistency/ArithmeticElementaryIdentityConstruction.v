(** Build identity extensions within a fixed elementary carrier, using the
    proved consecutive-variable shift constructor. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
  ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNumericConstructors ArithmeticScopeConstructors
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentConstructors
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticVariableListBounds ArithmeticVariableListSyntax
  ArithmeticVariableShiftBounds ArithmeticVariableShiftSyntax ArithmeticVariableShiftTotality ArithmeticElementaryIdentitySyntax.
Module ArithmeticElementaryIdentityConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticVariableListBounds.ArithmeticVariableListBounds ArithmeticVariableShiftBounds.ArithmeticVariableShiftBounds ArithmeticElementaryIdentitySyntax.ArithmeticElementaryIdentitySyntax.
Definition empty G N W R T A
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) : derives G (certificate N W T A Zero).
Proof.
  eapply introduce;apply and_intro.
  - apply and_intro;[apply empty_envelope|apply and_intro].
    + eapply ArithmeticVariableEnvironmentConstructors.empty;[exact MA|].
      eapply transitive;[apply (variables_head G N Zero Zero);[apply zero|apply zero|apply empty_envelope]|exact HC].
    + eapply ArithmeticHereditaryConstructors.scope_empty;[exact MT|].
      eapply transitive;[apply scope_head;[apply zero|apply empty_envelope]|exact HC].
  - eapply ArithmeticHereditaryConstructors.identity_empty;[exact MT|].
    eapply transitive;[apply identity_head;[apply zero|apply empty_envelope]|exact HC].
Defined.
Definition from_result G N W R T A k E F
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Succ k) N))
  (HI:derives G (fact T (Succ W) (slot Identity) [k;E]))
  (HP:derives G (ArithmeticVariableShiftSyntax.result N W T A Zero k E F)) : derives G (certificate N W T A (Succ k)).
Proof.
  assert (NZ:derives G (fact R (Succ W) Natural [Zero;Zero])).
  { apply ArithmeticNumericConstructors.zero;[exact MR|].
    eapply transitive;[apply ArithmeticNumericEnvelopes.head_bound,ArithmeticNumericEnvelopes.value_envelope|].
    eapply transitive;[apply numeric_capacity,zero|exact HC]. }
  assert (NV:derives G (envelope (exponent N k) (unary TVar (nc 0)))) by
    (eapply variable_envelope;[apply zero|apply ArithmeticNumericEnvelopes.value_envelope]).
  assert (BF:derives G (envelope (exponent N (Succ k)) (binary GExtend F (unary TVar (nc 0))))) by
    (apply extension_envelope;[eapply and_left;eapply and_left;eapply and_right;exact HP|exact NV]).
  eapply introduce;apply and_intro.
  - apply and_intro;[exact BF|apply and_intro].
    + eapply ArithmeticVariableEnvironmentConstructors.extension;[exact MA| |exact NZ|].
      * eapply and_left;eapply and_right;eapply and_left;eapply and_right;exact HP.
      * eapply transitive;[apply (variables_head G N Zero (Succ k));[apply zero|exact HK|exact BF]|exact HC].
    + eapply ArithmeticHereditaryConstructors.scope_extension;[exact MT| | |].
      * eapply and_right;eapply and_right;eapply and_left;eapply and_right;exact HP.
      * eapply (ArithmeticScopeConstructors.leaf _ true);[exact MR|exact NZ| |].
        -- eapply transitive;[apply successor_monotone,zero|exact HK].
        -- eapply transitive;[eapply variable_scope_head;[apply zero|apply ArithmeticNumericEnvelopes.value_envelope]|exact HC].
      * eapply transitive;[apply scope_head;[exact HK|exact BF]|exact HC].
  - eapply ArithmeticHereditaryConstructors.identity_extension;[exact MT|exact HI| |].
    + eapply and_right;eapply and_right;exact HP.
    + eapply transitive;[apply identity_head;[exact HK|exact BF]|exact HC].
Defined.
Definition from_entry G N W R T A k E
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Succ k) N))
  (HE:derives G (entry N W T A k E)) : derives G (certificate N W T A (Succ k)).
Proof.
  assert (BI:derives G (Le (Add (Succ Zero) k) N)).
  { eapply left_equality;[|exact HK].
    apply symmetry;eapply transitivity;[apply left_successor|apply successor,ArithmeticAdditionOrder.left_zero]. }
  pose proof (ArithmeticVariableShiftTotality.shift_total G N W R T A Zero k E MR MT MA HC BI
    (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ HE)))
    (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ HE)))) as HV.
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ S HK) as PK;cbn [rename_formula rename_term] in PK.
  pose proof (renaming _ _ S (and_right _ _ _ HE)) as PE;rewrite fact_rename in PE;cbn [map] in PE.
  eapply ex_elim;[exact HV|].
  unfold shift_formula;rewrite certificate_rename;cbn [rename_term].
  eapply from_result;[relax PR|relax PT|relax PA|relax PC|relax PK|relax PE|eapply and_right;apply here].
Defined.
Definition successor G N W R T A k
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le (Succ k) N))
  (HE:derives G (certificate N W T A k)) : derives G (certificate N W T A (Succ k)).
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
End ArithmeticElementaryIdentityConstruction.
Print Assumptions ArithmeticElementaryIdentityConstruction.from_result.
Print Assumptions ArithmeticElementaryIdentityConstruction.successor.
