(** Empty and successor scoped identities with both finite models constructed
    by bounded Separation. Only the numerical capacity remains a premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticFiniteSetActions ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticHereditaryFacts
  ArithmeticEnvironmentBuilderBounds ArithmeticIdentityEnvironmentSyntax ArithmeticIdentityEnvironmentConstruction ArithmeticIdentityModelSyntax.
Module ArithmeticIdentityModelConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticEnvironmentBuilderBounds.ArithmeticEnvironmentBuilderBounds ArithmeticIdentityEnvironmentSyntax.ArithmeticIdentityEnvironmentSyntax
  ArithmeticIdentityModelSyntax.ArithmeticIdentityModelSyntax.
Definition empty_from_original G B R (CC:derives G (Le (limit Zero) B))
  (BR:derives G (Le R (capacity (Succ B))))
  (MR:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model B R (Succ B))) : derives G (package B Zero).
Proof.
  pose proof (renaming _ _ Datatypes.S CC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ Datatypes.S BR) as PB;cbn [rename_formula] in PB.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G B R (Succ B) (Succ B))|].
  unfold shift_formula;rewrite package_rename;cbn [rename_term].
  eapply introduce;[apply under;exact PB|eapply and_left;apply here|].
  apply and_intro;[apply under;exact PR|].
  apply and_intro;[eapply and_right;apply here|].
  eapply ArithmeticIdentityEnvironmentConstruction.empty;[eapply and_right;apply here|apply under;exact PC].
Defined.
Definition empty G B (CC:derives G (Le (limit Zero) B)) : derives G (package B Zero).
Proof.
  pose proof (renaming _ _ Datatypes.S CC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G B (Succ B))|].
  unfold shift_formula;rewrite package_rename;cbn [rename_term].
  eapply empty_from_original;[apply under;exact PC|eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition successor_from_original G B R T V S n
  (MR:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model B R (Succ B) T (Succ B)))
  (HI:derives G (certificate B T n))
  (MS:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model V S (Succ V)))
  (BS:derives G (Le S (capacity (Succ V))))
  (CC:derives G (Le (limit B) V)) : derives G (package V (Succ n)).
Proof.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite certificate_rename in PI.
  pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticCheckerFacts.model_rename in PS.
  pose proof (renaming _ _ Datatypes.S BS) as PB;cbn [rename_formula] in PB.
  pose proof (renaming _ _ Datatypes.S CC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G V S (Succ V) (Succ V))|].
  unfold shift_formula;rewrite package_rename;cbn [rename_term].
  eapply introduce;[apply under;exact PB|eapply and_left;apply here|].
  apply and_intro;[apply under;exact PS|].
  apply and_intro;[eapply and_right;apply here|].
  eapply ArithmeticIdentityEnvironmentConstruction.successor;
    [apply under;exact PR|apply under;exact PS|apply under;exact PT|eapply and_right;apply here|
     apply under;exact PC|apply under;exact PI].
Defined.
Definition successor_from_models G B R T V n
  (MR:derives G (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model B R (Succ B) T (Succ B)))
  (HI:derives G (certificate B T n))
  (CC:derives G (Le (limit B) V)) : derives G (package V (Succ n)).
Proof.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite certificate_rename in PI.
  pose proof (renaming _ _ Datatypes.S CC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G V (Succ V))|].
  unfold shift_formula;rewrite package_rename;cbn [rename_term].
  eapply successor_from_original;
    [apply under;exact PR|apply under;exact PT|apply under;exact PI|eapply and_right;apply here|
     eapply and_left;apply here|apply under;exact PC].
Defined.
Definition successor G B V n (CC:derives G (Le (limit B) V))
  (HI:derives G (package B n)) : derives G (package V (Succ n)).
Proof.
  pose proof (push 2 (capacity (Succ B)) G _ CC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  unfold package in HI;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HI].
  unfold raise;rewrite package_rename;cbn [rename_term].
  eapply successor_from_models;
    [eapply and_left;apply here|eapply and_left;eapply and_right;apply here|
     eapply and_right;eapply and_right;apply here|apply under;exact PC].
Defined.
End ArithmeticIdentityModelConstruction.
Print Assumptions ArithmeticIdentityModelConstruction.empty.
Print Assumptions ArithmeticIdentityModelConstruction.successor.
