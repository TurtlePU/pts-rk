(** Actual bounded EA induction constructs every in-range consecutive-variable
    list in one fixed elementary carrier. No tower availability is required. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticCheckerFacts
  ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds ArithmeticVariableListSyntax ArithmeticVariableListConstruction.
Module ArithmeticVariableListTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticVariableListBounds.ArithmeticVariableListBounds
  ArithmeticVariableListSyntax.ArithmeticVariableListSyntax ArithmeticVariableListConstruction.ArithmeticVariableListConstruction.
Definition empty_at G N W R T A
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) : derives G (at_code N W T A Zero).
Proof.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  unfold at_code,point;apply all_intro,imp_intro,imp_intro.
  eapply empty;[relax PT|relax PA|relax PC|apply under,here].
Defined.
Definition successor_at G N W R T A k
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HP:derives G (at_code N W T A k)) : derives G (at_code N W T A (Succ k)).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (renaming _ _ S HP) as PP;rewrite at_rename in PP.
  unfold at_code,point;apply all_intro,imp_intro,imp_intro.
  eapply successor;[relax PR|relax PT|relax PA|relax PC|apply here|].
  eapply use_at;[relax PP|eapply successor_offset;apply here|eapply tail_interval;apply here].
Defined.
Definition all_lists G N W R T A
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) : derives G (All (property N W T A)).
Proof.
  apply induct;[apply at_bounded|rewrite property_inst;eapply empty_at;[exact MT|exact MA|exact HC]|].
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro;unfold property;rewrite at_subst,!next_shift;cbn [subst_term next_subst].
  eapply successor_at;[relax PR|relax PT|relax PA|relax PC|apply here].
Defined.
Definition list_total G N W R T A i k
  (MR:derives G (model W R (Succ W)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ W) T (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model W R (Succ W) A (Succ W)))
  (HC:derives G (Le (limit N) W)) (HI:derives G (Le i N)) (HK:derives G (Le (Add i k) N)) :
  derives G (certificate N W T A i k).
Proof.
  pose proof (all_elim G _ k (all_lists G N W R T A MR MT MA HC)) as H;rewrite property_inst in H.
  exact (use_at G N W T A i k H HI HK).
Defined.
End ArithmeticVariableListTotality.
Print Assumptions ArithmeticVariableListTotality.all_lists.
Print Assumptions ArithmeticVariableListTotality.list_total.
