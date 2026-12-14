(** Actual closed EA identity totality with all finite models constructed.
    The result is the existing literal scoped-identity package. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFiniteSetActions ArithmeticCheckerFacts ArithmeticOriginalModelExistence
  ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds ArithmeticElementaryIdentityTotality
  ArithmeticIdentityEnvironmentSyntax ArithmeticIdentityModelSyntax.
Module ArithmeticElementaryIdentityModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticVariableListBounds.ArithmeticVariableListBounds ArithmeticIdentityModelSyntax.ArithmeticIdentityModelSyntax.
Definition scoped G N W R T
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (HC:derives G (Le (limit N) W)) : derives G (ArithmeticIdentityEnvironmentSyntax.certificate W T N).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  eapply ex_elim;[exact (ArithmeticVariableEnvironmentProgram.exists_model G W R (Succ W) (Succ W))|].
  unfold shift_formula;rewrite ArithmeticIdentityEnvironmentSyntax.certificate_rename.
  eapply ArithmeticElementaryIdentityTotality.identity_total;[relax PR|relax PT|eapply and_right;apply here|relax PC].
Defined.
Definition from_original G N W R
  (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (BR:derives G (Le R (capacity (Succ W))))
  (HC:derives G (Le (limit N) W)) : derives G (package W N).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S BR) as PB;cbn [rename_formula] in PB.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G W R (Succ W) (Succ W))|].
  unfold shift_formula;rewrite package_rename.
  eapply introduce;[relax PB|eapply and_left;apply here|].
  apply and_intro;[relax PR|apply and_intro;[eapply and_right;apply here|]].
  eapply scoped;[relax PR|eapply and_right;apply here|relax PC].
Defined.
Definition construct G N W (HC:derives G (Le (limit N) W)) : derives G (package W N).
Proof.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G W (Succ W))|].
  unfold shift_formula;rewrite package_rename.
  eapply from_original;[eapply and_right;apply here|eapply and_left;apply here|relax PC].
Defined.
Definition elementary G N : derives G (package (limit N) N).
Proof. apply construct,reflexive. Defined.
Definition universal : derives [] (All (package (limit (Var 0)) (Var 0))).
Proof. apply all_intro,elementary. Defined.
End ArithmeticElementaryIdentityModels.
Print Assumptions ArithmeticElementaryIdentityModels.construct.
Print Assumptions ArithmeticElementaryIdentityModels.elementary.
Print Assumptions ArithmeticElementaryIdentityModels.universal.
