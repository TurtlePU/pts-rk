(** Construct the source identity model, output worker and entry model.
    Only the original syntax/normal input models and numerical bounds are supplied. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFiniteSetActions ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackImageSyntax
  ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticVariableListBounds
  ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations ArithmeticElementaryIdentityExport
  ArithmeticIdentityReplacementTotality ArithmeticIdentityReplacementPackage.
Module ArithmeticIdentityReplacementModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticIdentityReplaceSetup.ArithmeticIdentityReplaceSetup
  ArithmeticIdentityReplaceSyntax.ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations.ArithmeticIdentityReplaceOperations
  ArithmeticIdentityReplacementPackage.ArithmeticIdentityReplacementPackage.
Definition with_identity G q P r n t E (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HN:derives G (normal q P n t)) (HI:derives G (identity P n E)) :
  derives G (certificate (syntax_bound P) (worker_bound P) (worker_table P) r n t).
Proof.
  eapply introduce;[exact (identity_code G P n E HI)|apply and_intro].
  - exact (source_fact G P ArithmeticHereditaryProgram.Identity [n;E] HM HI).
  - exact (ArithmeticIdentityReplacementTotality.replace_identity G q P r n E t HM HR HN HI).
Defined.
Definition in_models G q P r n t (HM:derives G (conditions P)) (HR:derives G (Le r (syntax_bound P)))
  (HN:derives G (normal q P n t)) : derives G (certificate (syntax_bound P) (worker_bound P) (worker_table P) r n t).
Proof.
  pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
  pose proof (renaming _ _ S HR) as PR;cbn [rename_formula] in PR.
  pose proof (renaming _ _ S HN) as PN;rewrite normal_rename in PN.
  eapply ex_elim;[exact (ArithmeticElementaryIdentityExport.identity_at G (normal_bound P) (syntax_bound P) (syntax_bound P)
    (syntax_table P) (source_table P) n (original_model G P HM) (source_model G P HM) (identity_capacity G P HM)
    (identity_capacity G P HM) (normal_length G q P n t HN))|].
  unfold shift_formula;rewrite certificate_rename.
  eapply (with_identity _ q (rename_parameters S P));[relax PM|relax PR|relax PN|eapply and_left;eapply and_right;apply here].
Defined.
Definition aux_bound B W:=ArithmeticVariableEnvironmentProgram.query (Succ (Succ B)) W.
Lemma aux_bound_rename B W f : rename_term f (aux_bound B W)=aux_bound (rename_term f B) (rename_term f W).
Proof. unfold aux_bound;rewrite ArithmeticVariableEnvironmentProgram.query_rename;reflexivity. Qed.
Definition from_models G q V B W R N T U r n t
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MT:derives G (ArithmeticHereditaryFacts.model B R (Succ B) T (Succ B)))
  (MU:derives G (ArithmeticHereditaryFacts.model W R (Succ B) U (Succ W)))
  (CV:derives G (Le (ArithmeticVariableListBounds.limit V) B))
  (CW:derives G (Le (ArithmeticVariableListBounds.limit B) W))
  (HR:derives G (Le r B))
  (HN:derives G (ArithmeticCheckerFacts.fact N (Succ V)
    (ArithmeticNormalizedProgram.slot (ArithmeticReadbackImageSyntax.normal_op q)) [n;t])) :
  derives G (certificate B W U r n t).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MU) as PU;rewrite ArithmeticHereditaryFacts.model_rename in PU.
  pose proof (renaming _ _ S CV) as PV;cbn [rename_formula] in PV;rewrite ArithmeticVariableListBounds.limit_rename in PV.
  pose proof (renaming _ _ S CW) as PW;cbn [rename_formula] in PW;rewrite ArithmeticVariableListBounds.limit_rename in PW.
  pose proof (renaming _ _ S HR) as PS;cbn [rename_formula] in PS.
  pose proof (renaming _ _ S HN) as PH;rewrite ArithmeticCheckerFacts.fact_rename in PH.
  eapply ex_elim;[exact (ArithmeticVariableEnvironmentProgram.exists_model G (aux_bound B W) R (Succ B) (Succ (aux_bound B W)))|].
  unfold shift_formula;rewrite certificate_rename.
  eapply (in_models _ q (IdentityReplaceParameters (shift_term B) (shift_term V) (shift_term W)
    (aux_bound (shift_term B) (shift_term W)) (shift_term R) (shift_term N) (shift_term T) (shift_term U) (Var 0)));
    [|relax PS|relax PH].
  unfold conditions;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table source_table worker_table entry_table].
  apply and_intro;[relax PR|apply and_intro;[relax PN|apply and_intro;[relax PT|apply and_intro;[relax PU|]]]].
  apply and_intro;[eapply and_right;apply here|apply and_intro;[relax PV|apply and_intro;[relax PW|apply reflexive]]].
Defined.
Definition from_worker G q V B W R N U r n t
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MU:derives G (ArithmeticHereditaryFacts.model W R (Succ B) U (Succ W)))
  (CV:derives G (Le (ArithmeticVariableListBounds.limit V) B))
  (CW:derives G (Le (ArithmeticVariableListBounds.limit B) W)) (HR:derives G (Le r B))
  (HN:derives G (ArithmeticCheckerFacts.fact N (Succ V)
    (ArithmeticNormalizedProgram.slot (ArithmeticReadbackImageSyntax.normal_op q)) [n;t])) : derives G (certificate B W U r n t).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (renaming _ _ S MU) as PU;rewrite ArithmeticHereditaryFacts.model_rename in PU.
  pose proof (renaming _ _ S CV) as PV;cbn [rename_formula] in PV;rewrite ArithmeticVariableListBounds.limit_rename in PV.
  pose proof (renaming _ _ S CW) as PW;cbn [rename_formula] in PW;rewrite ArithmeticVariableListBounds.limit_rename in PW.
  pose proof (renaming _ _ S HR) as PS;cbn [rename_formula] in PS.
  pose proof (renaming _ _ S HN) as PH;rewrite ArithmeticCheckerFacts.fact_rename in PH.
  eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G B R (Succ B) (Succ B))|].
  unfold shift_formula;rewrite certificate_rename.
  eapply from_models;[relax PR|relax PN|eapply and_right;apply here|relax PU|relax PV|relax PW|relax PS|relax PH].
Defined.
Definition construct G q V B W R N r n t
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (CV:derives G (Le (ArithmeticVariableListBounds.limit V) B))
  (CW:derives G (Le (ArithmeticVariableListBounds.limit B) W)) (HR:derives G (Le r B))
  (HN:derives G (ArithmeticCheckerFacts.fact N (Succ V)
    (ArithmeticNormalizedProgram.slot (ArithmeticReadbackImageSyntax.normal_op q)) [n;t])) : derives G (package B W R r n t).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (renaming _ _ S CV) as PV;cbn [rename_formula] in PV;rewrite ArithmeticVariableListBounds.limit_rename in PV.
  pose proof (renaming _ _ S CW) as PW;cbn [rename_formula] in PW;rewrite ArithmeticVariableListBounds.limit_rename in PW.
  pose proof (renaming _ _ S HR) as PS;cbn [rename_formula] in PS.
  pose proof (renaming _ _ S HN) as PH;rewrite ArithmeticCheckerFacts.fact_rename in PH.
  eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G W R (Succ B) (Succ W))|].
  unfold shift_formula;rewrite package_rename.
  eapply package_intro;[eapply and_left;apply here|apply and_intro;[eapply and_right;apply here|]].
  eapply from_worker;[relax PR|relax PN|eapply and_right;apply here|relax PV|relax PW|relax PS|relax PH].
Defined.
End ArithmeticIdentityReplacementModels.
Print Assumptions ArithmeticIdentityReplacementModels.construct.
