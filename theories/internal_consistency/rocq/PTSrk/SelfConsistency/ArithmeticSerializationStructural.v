(** Serialize original unary and binary annotated nodes, and obtain their
    literal Code guard by the existing Binary bridge. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairDeductions
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSerializationBounds ArithmeticSerializationSyntax
  ArithmeticSerializationCarrier ArithmeticSerializationConstructors ArithmeticSerializationAtoms ArithmeticSerializationPairs.
Module ArithmeticSerializationStructural.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSerializationBounds.ArithmeticSerializationBounds
  ArithmeticSerializationSyntax.ArithmeticSerializationSyntax ArithmeticSerializationCarrier.ArithmeticSerializationCarrier.
Definition unary_certificate G W T tag a (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit (unary tag a)) W)) (HA:derives G (certificate W T a)) :
  derives G (certificate W T (unary tag a)).
Proof.
  eapply ArithmeticSerializationPairs.pair_certificate;[exact HM|exact HC| |exact HA].
  apply ArithmeticSerializationAtoms.atom_certificate;[exact HM|].
  eapply transitive;[apply limit_monotone,forget_successor,ArithmeticPairDeductions.left_bound|exact HC].
Defined.
Definition binary_certificate G W T tag a b (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit (binary tag a b)) W)) (HA:derives G (certificate W T a))
  (HB:derives G (certificate W T b)) : derives G (certificate W T (binary tag a b)).
Proof.
  apply unary_certificate;[exact HM|exact HC|].
  apply ArithmeticSerializationPairs.pair_certificate;[exact HM| |exact HA|exact HB].
  eapply transitive;[apply limit_monotone,forget_successor,ArithmeticPairDeductions.right_bound|exact HC].
Defined.
Definition certificate_code G W T t (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit t) W)) (HF:derives G (certificate W T t)) : derives G (fact T (Succ W) Code [t]).
Proof.
  pose proof (push 2 (Exp (exponent t)) G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 (Exp (exponent t)) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  unfold certificate in HF;eapply eliminate;[|exact HF].
  unfold raise;rewrite fact_rename;cbn [map].
  eapply ArithmeticSerializationConstructors.code;[apply under;exact PM|
    eapply and_right;eapply and_right;eapply and_right;apply here|apply code_head;apply under;exact PC].
Defined.
End ArithmeticSerializationStructural.
Print Assumptions ArithmeticSerializationStructural.binary_certificate.
Print Assumptions ArithmeticSerializationStructural.certificate_code.
