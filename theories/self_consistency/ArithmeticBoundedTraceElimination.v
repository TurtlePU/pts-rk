(** Preserve the bound already present in predicate-only traces when graph
    auxiliaries are eliminated. Every original existential witness and both
    values of every arithmetic atom remain explicitly bounded. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticTermGraphs ArithmeticGraphDeductions ArithmeticTraceSyntax ArithmeticTraceDeductions
  ArithmeticProgramTrace ArithmeticCheckerArithmetization ArithmeticCheckerProgram ArithmeticCheckerRules.
Module ArithmeticBoundedTraceElimination.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticTermGraphs.ArithmeticTermGraphs
  ArithmeticGraphDeductions.ArithmeticGraphDeductions ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticTraceDeductions.ArithmeticTraceDeductions ArithmeticProgramTrace.ArithmeticProgramTrace.
Definition bounds w rho s t := And (Le (rename_term rho s) (Var w)) (Le (rename_term rho t) (Var w)).
Fixpoint bounded_functional w rho A := match A with
| TEq s t=>And (bounds w rho s t) (Eq (rename_term rho s) (rename_term rho t))
| TLe s t=>And (bounds w rho s t) (Le (rename_term rho s) (rename_term rho t))
| TFalse=>Bot
| TAnd A B=>And (bounded_functional w rho A) (bounded_functional w rho B)
| TOr A B=>Or (bounded_functional w rho A) (bounded_functional w rho B)
| TAll b A=>BAll (Var (rho b)) (bounded_functional (S w) (lift_rename rho) A)
| TEx A=>BEx (Var w) (bounded_functional (S w) (lift_rename rho) A) end.
Lemma bounded_matrix A : forall w rho,bounded (bounded_functional w rho A).
Proof. induction A;intros;cbn [bounded_functional bounds];repeat constructor;auto. Qed.
Definition atom_bounds rel G w rho s t (D:derives G (embed (flatten_atom rel w rho s t))) :
  derives G (bounds w rho s t).
Proof.
  eapply ex_elim;[exact D|].
  eapply ex_elim;[eapply and_right;apply here|].
  cbn [bounds shift_formula rename_formula rename_term];rewrite !rename_term_comp.
  apply and_intro.
  - eapply left_equality.
    + apply symmetry;eapply graph_deduction;eapply and_left;eapply and_right;apply here.
    + eapply and_left;apply under,here.
  - eapply left_equality.
    + apply symmetry;eapply graph_deduction;eapply and_left;eapply and_right;eapply and_right;apply here.
    + eapply and_left;apply here.
Defined.
Definition eliminate A : forall G w rho,derives G (embed (flatten w rho A))->
  derives G (bounded_functional w rho A).
Proof.
  induction A;intros G w rho D;cbn [bounded_functional].
  - apply and_intro;[eapply atom_bounds;exact D|exact (flatten_deduction (TEq t t0) w rho G D)].
  - apply and_intro;[eapply atom_bounds;exact D|exact (flatten_deduction (TLe t t0) w rho G D)].
  - exact D.
  - apply and_intro;[eapply IHA1;eapply and_left|eapply IHA2;eapply and_right];exact D.
  - eapply or_elim;[exact D|apply or_left;eapply IHA1,here|apply or_right;eapply IHA2,here].
  - pose proof (fresh_all G _ D) as H.
    apply all_intro,imp_intro;eapply IHA;eapply imp_elim;[apply under;exact H|apply here].
  - eapply ex_elim;[exact D|].
    apply fresh_exists,and_intro;[eapply and_left;apply here|].
    eapply IHA;eapply and_right;apply here.
Defined.
Definition forget A : forall G w rho,derives G (bounded_functional w rho A)->
  derives G (rename_formula rho (functional A)).
Proof.
  induction A;intros G w rho D;cbn [functional rename_formula];
    cbn [bounded_functional] in D.
  - eapply and_right;exact D.
  - eapply and_right;exact D.
  - exact D.
  - apply and_intro;[eapply IHA1;eapply and_left|eapply IHA2;eapply and_right];exact D.
  - eapply or_elim;[exact D|apply or_left;eapply IHA1,here|apply or_right;eapply IHA2,here].
  - pose proof (fresh_all G _ D) as H.
    apply all_intro,imp_intro;eapply IHA;eapply imp_elim;[apply under;exact H|apply here].
  - eapply ex_elim;[exact D|];apply fresh_exists;eapply IHA;eapply and_right;apply here.
Defined.
Definition trace_bounds P x : derives [] (Imp (embed (predicate_trace P x))
  (bounded_functional 0 S (trace P x))).
Proof. apply imp_intro,eliminate,here. Defined.
Definition checker_trace_bounds : derives [] (Imp (embed ArithmeticCheckerArithmetization.A)
  (bounded_functional 0 S (trace ArithmeticCheckerRules.program
    (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.BottomQuery [Var 0])))).
Proof. apply trace_bounds. Defined.
End ArithmeticBoundedTraceElimination.
Print Assumptions ArithmeticBoundedTraceElimination.eliminate.
Print Assumptions ArithmeticBoundedTraceElimination.checker_trace_bounds.
