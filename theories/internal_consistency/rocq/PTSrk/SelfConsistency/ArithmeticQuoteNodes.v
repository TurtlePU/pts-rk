(** Eliminate the bounded child scripts and assemble their literal parent
    readback. The original normal fact keeps the common source carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerProgram ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases
  ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax ArithmeticQuoteConstructors.
Module ArithmeticQuoteNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticQuoteEnvelopes.ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax.ArithmeticQuoteOutputSyntax.
Definition with_first G q V T Z U R m n a b da (HM:derives G (model Z R m U (Succ Z)))
  (HC:derives G (Le (limit V) Z))
  (HN:derives G (fact T (Succ V) (normal_op (normal q)) [n;binary (tag q) a b]))
  (HA:derives G (envelope (exponent (first_normal q) a) da))
  (HFA:derives G (fact U (Succ Z) (op (first_normal q)) [n;a;da;a]))
  (HB:derives G (certificate true Z U (next q n) b)) :
  derives G (certificate (normal q) Z U n (binary (tag q) a b)).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite fact_rename in PN;cbn [map] in PN;rewrite binary_rename in PN.
  pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite envelope_rename,exponent_rename in PA.
  pose proof (renaming _ _ Datatypes.S HFA) as PFA;rewrite fact_rename in PFA;cbn [map] in PFA.
  eapply ex_elim;[exact HB|].
  unfold shift_formula;rewrite certificate_rename,binary_rename.
  eapply ArithmeticQuoteConstructors.node;[apply under;exact PM|apply under;exact PC|apply under;exact PN|
    apply under;exact PA|apply under;exact PFA|eapply and_left;eapply and_right;apply here|].
  destruct q;cbn [next];eapply and_right;eapply and_right;apply here.
Defined.
Definition node_total G q V T Z U R m n a b (HM:derives G (model Z R m U (Succ Z)))
  (HC:derives G (Le (limit V) Z))
  (HN:derives G (fact T (Succ V) (normal_op (normal q)) [n;binary (tag q) a b]))
  (HA:derives G (certificate (first_normal q) Z U n a))
  (HB:derives G (certificate true Z U (next q n) b)) :
  derives G (certificate (normal q) Z U n (binary (tag q) a b)).
Proof.
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite fact_rename in PN;cbn [map] in PN;rewrite binary_rename in PN.
  pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite certificate_rename,next_rename in PB.
  eapply ex_elim;[exact HA|].
  unfold shift_formula;rewrite certificate_rename,binary_rename.
  eapply with_first;[apply under;exact PM|apply under;exact PC|apply under;exact PN|
    eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|apply under;exact PB].
Defined.
End ArithmeticQuoteNodes.
Print Assumptions ArithmeticQuoteNodes.node_total.
