(** Assemble bounded Binary witnesses with the literal pairing clause.
    Positivity supplies the bounded predecessor needed by its original guard. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticOrderDifference ArithmeticTreeCodes ArithmeticCallSyntax
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticSerializationLaws ArithmeticSerializationBounds ArithmeticSerializationSyntax ArithmeticSerializationCarrier ArithmeticSerializationConstructors.
Module ArithmeticSerializationPairs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax
  ArithmeticSerializationCarrier.ArithmeticSerializationCarrier.
Definition pair_values G W T a b ba da bb db r (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit (pair_term a b)) W)) (HA:derives G (point W T a ba da)) (HB:derives G (point W T b bb db))
  (HE:derives G (Eq bb (Succ r))) : derives G (certificate W T (pair_term a b)).
Proof.
  pose proof (node_length G a b da db (and_left _ _ _ (and_right _ _ _ HA)) (and_left _ _ _ (and_right _ _ _ HB))) as HD.
  pose proof (ArithmeticSerializationLaws.length_bound G ba da bb db r
    (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HA)))
    (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HB))) HE) as HV.
  eapply introduce;apply and_intro;[apply ArithmeticSerializationLaws.positive|apply and_intro;[exact HD|apply and_intro;[exact HV|]]].
  eapply ArithmeticSerializationConstructors.pair_binary;[exact HM|
    exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HA)))|
    exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HB)))| |apply binary_head;[exact HC|exact HD|exact HV]].
  eapply ArithmeticEquality.transitivity;[apply ArithmeticSerializationLaws.equation|].
  apply addition_right,multiplication_right,symmetry;exact HE.
Defined.
Definition pair_points G W T a b ba da bb db (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit (pair_term a b)) W)) (HA:derives G (point W T a ba da)) (HB:derives G (point W T b bb db)) :
  derives G (certificate W T (pair_term a b)).
Proof.
  pose proof (renaming _ _ S HM) as PM;rewrite model_rename in PM.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename,pair_rename in PC.
  pose proof (renaming _ _ S HA) as PA;rewrite point_rename in PA.
  pose proof (renaming _ _ S HB) as PB;rewrite point_rename in PB.
  eapply ex_elim;[exact (ArithmeticOrderDifference.total G (Succ Zero) bb (and_left _ _ _ HB))|].
  unfold shift_formula;rewrite certificate_rename,pair_rename.
  eapply pair_values;[apply under;exact PM|apply under;exact PC|apply under;exact PA|apply under;exact PB|].
  eapply ArithmeticEquality.transitivity;[eapply and_right;apply here|].
  eapply ArithmeticEquality.transitivity;[apply left_successor|apply successor,ArithmeticAdditionOrder.left_zero].
Defined.
Definition pair_right G W T a b ba da (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit (pair_term a b)) W)) (HA:derives G (point W T a ba da)) (HB:derives G (certificate W T b)) :
  derives G (certificate W T (pair_term a b)).
Proof.
  pose proof (push 2 (Exp (exponent b)) G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 (Exp (exponent b)) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename,pair_rename in PC.
  pose proof (push 2 (Exp (exponent b)) G _ HA) as PA;unfold raise in PA;rewrite point_rename in PA.
  unfold certificate in HB;eapply eliminate;[|exact HB].
  unfold raise;rewrite certificate_rename,pair_rename.
  eapply pair_points;[apply under;exact PM|apply under;exact PC|apply under;exact PA|apply here].
Defined.
Definition pair_certificate G W T a b (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit (pair_term a b)) W)) (HA:derives G (certificate W T a)) (HB:derives G (certificate W T b)) :
  derives G (certificate W T (pair_term a b)).
Proof.
  pose proof (push 2 (Exp (exponent a)) G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 (Exp (exponent a)) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename,pair_rename in PC.
  pose proof (push 2 (Exp (exponent a)) G _ HB) as PB;unfold raise in PB;rewrite certificate_rename in PB.
  unfold certificate in HA;eapply eliminate;[|exact HA].
  unfold raise;rewrite certificate_rename,pair_rename.
  eapply pair_right;[apply under;exact PM|apply under;exact PC|apply here|apply under;exact PB].
Defined.
End ArithmeticSerializationPairs.
Print Assumptions ArithmeticSerializationPairs.pair_certificate.
