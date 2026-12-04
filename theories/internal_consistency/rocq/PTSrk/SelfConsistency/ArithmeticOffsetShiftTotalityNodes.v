(** Combine two bounded offset outputs using the annotated binary clause.
    The source-dependent envelope closes before the new fact is introduced. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticBinaryConstructors ArithmeticOffsetShiftProgram ArithmeticOffsetShiftConstructors ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftEnvelopes
  ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftConstructionCarrier.
Module ArithmeticOffsetShiftTotalityNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticOffsetShiftEnvelopes.ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftOutputSyntax.ArithmeticOffsetShiftOutputSyntax
  ArithmeticOffsetShiftConstructionCarrier.ArithmeticOffsetShiftConstructionCarrier.
Definition values G q B S W R T d n k a b x y (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HK:derives G (Le k n))
  (HF:derives G (fact S (Succ B) Scope [n;binary (tag q) a b]))
  (HA:derives G (envelope (exponent d n a) x)) (HFA:derives G (fact T (Succ W) Shift [k;d;a;x]))
  (HB:derives G (envelope (exponent d (next q n) b) y)) (HFB:derives G (fact T (Succ W) Shift [next q k;d;b;y])) :
  derives G (certificate W T d n k (binary (tag q) a b)).
Proof.
  pose proof (ArithmeticOffsetShiftEnvelopes.binary_envelope G q d n a b x y HA HB) as HU.
  eapply introduce;[exact HU|].
  eapply ArithmeticOffsetShiftConstructors.node;[exact MT|exact HFA|exact HFB|].
  exact (head_bound G B S W d n k _ _ HC HD HK HF HU).
Defined.
Definition with_first G q B S W R T d n k a b x (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HK:derives G (Le k n))
  (HF:derives G (fact S (Succ B) Scope [n;binary (tag q) a b]))
  (HA:derives G (envelope (exponent d n a) x)) (HFA:derives G (fact T (Succ W) Shift [k;d;a;x]))
  (HB:derives G (certificate W T d (next q n) (next q k) b)) :
  derives G (certificate W T d n k (binary (tag q) a b)).
Proof.
  pose proof (renaming _ _ Datatypes.S MT) as PM;rewrite ArithmeticOffsetShiftProgram.model_rename in PM.
  pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S HD) as PD.
  pose proof (renaming _ _ Datatypes.S HK) as PK.
  pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF;rewrite binary_rename in PF.
  pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite envelope_rename,exponent_rename in PA.
  pose proof (renaming _ _ Datatypes.S HFA) as PFA;rewrite fact_rename in PFA;cbn [map] in PFA.
  eapply ex_elim;[exact HB|].
  unfold shift_formula;rewrite certificate_rename,binary_rename.
  eapply values;[apply under;exact PM|apply under;exact PC|apply under;exact PD|apply under;exact PK|apply under;exact PF|
    apply under;exact PA|apply under;exact PFA| |].
  - destruct q;cbn [next];eapply and_left;eapply and_right;apply here.
  - destruct q;cbn [next];eapply and_right;eapply and_right;apply here.
Defined.
Definition node_total G q B S W R T d n k a b (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HK:derives G (Le k n))
  (HF:derives G (fact S (Succ B) Scope [n;binary (tag q) a b]))
  (HA:derives G (certificate W T d n k a)) (HB:derives G (certificate W T d (next q n) (next q k) b)) :
  derives G (certificate W T d n k (binary (tag q) a b)).
Proof.
  pose proof (renaming _ _ Datatypes.S MT) as PM;rewrite ArithmeticOffsetShiftProgram.model_rename in PM.
  pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S HD) as PD.
  pose proof (renaming _ _ Datatypes.S HK) as PK.
  pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF;rewrite binary_rename in PF.
  pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite certificate_rename,!next_rename in PB.
  eapply ex_elim;[exact HA|].
  unfold shift_formula;rewrite certificate_rename,binary_rename.
  eapply with_first;[apply under;exact PM|apply under;exact PC|apply under;exact PD|apply under;exact PK|apply under;exact PF|
    eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|apply under;exact PB].
Defined.
End ArithmeticOffsetShiftTotalityNodes.
Print Assumptions ArithmeticOffsetShiftTotalityNodes.node_total.
