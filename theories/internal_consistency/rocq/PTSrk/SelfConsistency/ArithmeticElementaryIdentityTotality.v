(** Bounded induction constructs all identities through N in one carrier.
    At the endpoint its EnvScope is exactly [N;N;E]. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticCheckerFacts
  ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds
  ArithmeticElementaryIdentitySyntax ArithmeticElementaryIdentityConstruction ArithmeticIdentityEnvironmentSyntax.
Module ArithmeticElementaryIdentityTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticVariableListBounds.ArithmeticVariableListBounds
  ArithmeticElementaryIdentitySyntax.ArithmeticElementaryIdentitySyntax.
Definition all_identities G N W R T A
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) : derives G (All (property N W T A)).
Proof.
  apply induct;[apply point_bounded|rewrite property_inst;apply imp_intro;
    eapply ArithmeticElementaryIdentityConstruction.empty;[relax MT|relax MA|relax HC]|].
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro;unfold property;rewrite point_subst,!next_shift;cbn [subst_term next_subst].
  apply imp_intro;eapply ArithmeticElementaryIdentityConstruction.successor;[relax PR|relax PT|relax PA|relax PC|apply here|].
  eapply imp_elim;[apply under,here|apply forget_successor,here].
Defined.
Definition identity_at G N W R T A k
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HK:derives G (Le k N)) : derives G (certificate N W T A k).
Proof.
  pose proof (all_elim G _ k (all_identities G N W R T A MR MT MA HC)) as H;rewrite property_inst in H.
  exact (imp_elim _ _ _ H HK).
Defined.
Definition scoped_certificate G N W T A (HI:derives G (certificate N W T A N)) :
  derives G (ArithmeticIdentityEnvironmentSyntax.certificate W T N).
Proof.
  eapply ex_elim;[exact HI|].
  unfold shift_formula;rewrite ArithmeticIdentityEnvironmentSyntax.certificate_rename.
  eapply ArithmeticIdentityEnvironmentSyntax.introduce.
  - eapply and_right;eapply and_right;apply here.
  - eapply and_right;eapply and_right;eapply and_left;eapply and_right;apply here.
Defined.
Definition identity_total G N W R T A
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) : derives G (ArithmeticIdentityEnvironmentSyntax.certificate W T N).
Proof. apply (scoped_certificate G N W T A);eapply identity_at;[exact MR|exact MT|exact MA|exact HC|apply reflexive]. Defined.
End ArithmeticElementaryIdentityTotality.
Print Assumptions ArithmeticElementaryIdentityTotality.all_identities.
Print Assumptions ArithmeticElementaryIdentityTotality.identity_total.
