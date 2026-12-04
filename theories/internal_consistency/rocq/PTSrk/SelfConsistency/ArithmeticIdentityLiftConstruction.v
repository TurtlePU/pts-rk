(** Construct binder lifting of an arbitrary accepted identity in one fixed
    carrier, using bounded identity totality and actual parent functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentFunctionality
  ArithmeticVariableListBounds ArithmeticElementaryIdentityExport.
Module ArithmeticIdentityLiftConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.
Definition entry W T n E F:=And (fact T (Succ W) EnvShift [E;F])
  (fact T (Succ W) Identity [Succ n;binary GExtend F (unary TVar Zero)]).
Definition certificate W T n E:=BEx W (entry (shift_term W) (shift_term T) (shift_term n) (shift_term E) (Var 0)).
Lemma entry_bounded W T n E F : bounded (entry W T n E F).
Proof. apply bounded_and;apply fact_bounded. Qed.
Lemma certificate_bounded W T n E : bounded (certificate W T n E).
Proof. apply bounded_ex,entry_bounded. Qed.
Lemma entry_rename W T n E F f : rename_formula f (entry W T n E F)=
  entry (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f E) (rename_term f F).
Proof. unfold entry;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];rewrite binary_rename,unary_rename;reflexivity. Qed.
Lemma entry_subst W T n E F s : subst_formula s (entry W T n E F)=
  entry (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s E) (subst_term s F).
Proof. unfold entry,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma certificate_rename W T n E f : rename_formula f (certificate W T n E)=
  certificate (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f E).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite entry_rename,!rename_shift;reflexivity. Qed.
Definition introduce G W T n E F (BF:derives G (Le F W)) (HF:derives G (entry W T n E F)) :
  derives G (certificate W T n E).
Proof.
  apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero].
  rewrite entry_subst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;assumption.
Defined.
Definition from_view G B R T n E H
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model B R (Succ B) T (Succ B)))
  (HI:derives G (fact T (Succ B) Identity [n;E]))
  (HN:derives G (fact T (Succ B) Identity [Succ n;H]))
  (HV:derives G (ArithmeticIdentityEnvironmentViews.result B T n H)) : derives G (certificate B T n E).
Proof.
  pose proof (push 2 B G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (push 2 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 2 B G _ HI) as PI;unfold raise in PI;rewrite fact_rename in PI.
  pose proof (push 2 B G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
  unfold ArithmeticIdentityEnvironmentViews.result in HV.
  eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite certificate_rename.
  eapply introduce;[apply under;exact (variable_bound 2 B G 0 ltac:(auto))|].
  apply and_intro.
  - eapply transport;[|eapply and_right;eapply and_right;apply here].
    split;[|split;[apply eq_reflexivity|exact tt]].
    eapply ArithmeticIdentityEnvironmentFunctionality.identity_unique;
      [relax PR|relax PT|eapply and_left;eapply and_right;apply here|relax PI].
  - eapply transport;[|relax PN].
    split;[apply eq_reflexivity|split;[eapply and_left;apply here|exact tt]].
Defined.
Definition lift G N B R T n E
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model B R (Succ B) T (Succ B)))
  (CB:derives G (Le (ArithmeticVariableListBounds.limit N) B))
  (HC:derives G (Le (Succ n) N))
  (HI:derives G (fact T (Succ B) Identity [n;E])) : derives G (certificate B T n E).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ S HI) as PI;rewrite fact_rename in PI.
  eapply ex_elim;[exact (ArithmeticElementaryIdentityExport.identity_at G N B B R T (Succ n) MR MT CB CB HC)|].
  unfold shift_formula;rewrite certificate_rename.
  eapply from_view;[relax PR|relax PT|relax PI|eapply and_left;eapply and_right;apply here|].
  eapply ArithmeticIdentityEnvironmentViews.successor_view;[relax PT|eapply and_left;eapply and_right;apply here].
Defined.
End ArithmeticIdentityLiftConstruction.
Print Assumptions ArithmeticIdentityLiftConstruction.lift.
