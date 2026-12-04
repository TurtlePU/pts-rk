(** Readback normality survives enlargement of the original syntax model.
    The intermediate auxiliary model is constructed inside EA, then eliminated;
    it is not an extra semantic premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax ArithmeticNormalCarrier ArithmeticReadbackNormality
  ArithmeticRelativeModelCarrier ArithmeticNormalizedModelExistence.
Module ArithmeticReadbackNormalTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticNormalCarrier.ArithmeticNormalCarrier ArithmeticNormalizedModelExistence.ArithmeticNormalizedModelExistence.
Definition readback_normal G normal V Z B W R S T U k t d v
  (HC:derives G (Le B W)) (HN:derives G (Le (limit V) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HF:derives G (fact T (Succ V) (op normal) [k;t;d;v])) :
  derives G (fact U (Succ Z) (normal_op normal) [k;v]).
Proof.
  pose proof (renaming _ _ Datatypes.S HC) as Hcapacity;cbn [rename_formula] in Hcapacity.
  pose proof (renaming _ _ Datatypes.S HN) as Hnormalcapacity;cbn [rename_formula] in Hnormalcapacity;rewrite limit_rename in Hnormalcapacity.
  pose proof (renaming _ _ Datatypes.S HR) as Hsmall;rewrite ArithmeticCheckerFacts.model_rename in Hsmall.
  pose proof (renaming _ _ Datatypes.S HS) as Hlarge;rewrite ArithmeticCheckerFacts.model_rename in Hlarge.
  pose proof (renaming _ _ Datatypes.S HT) as Hsource;rewrite model_rename in Hsource.
  pose proof (renaming _ _ Datatypes.S HU) as Htarget;rewrite model_rename in Htarget.
  pose proof (renaming _ _ Datatypes.S HF) as Hread;rewrite fact_rename in Hread;cbn [map] in Hread.
  eapply ex_elim;[exact (exists_model G V S (Succ W) (Succ V))|].
  unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
  eapply (ArithmeticReadbackNormality.readback_normal _ normal);
    [eapply and_right;apply here|apply under;exact Htarget|apply under;exact Hnormalcapacity|].
  eapply ArithmeticRelativeModelCarrier.two_model_fact;
    [apply reflexive|apply under;exact Hcapacity|apply under;exact Hsmall|apply under;exact Hlarge|
      apply under;exact Hsource|eapply and_right;apply here|apply under;exact Hread].
Defined.
End ArithmeticReadbackNormalTransport.
Print Assumptions ArithmeticReadbackNormalTransport.readback_normal.
