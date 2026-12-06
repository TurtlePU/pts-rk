(** A fixed explicit capacity covers offsets through B+2 and list codes W. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticVariableEnvironmentProgram.
Module ArithmeticVariableEnvironmentBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticVariableEnvironmentProgram.ArithmeticVariableEnvironmentProgram.
Definition cover B W L:=Le (query (Succ (Succ B)) W) L.
Lemma cover_rename B W L f : rename_formula f (cover B W L)=
  cover (rename_term f B) (rename_term f W) (rename_term f L).
Proof. unfold cover;cbn [rename_formula rename_term];rewrite query_rename;reflexivity. Qed.
Definition head_bound G B W L i E (HC:derives G (cover B W L))
  (HI:derives G (Le i (Succ (Succ B)))) (HE:derives G (Le E W)) : derives G (Le (query i E) L).
Proof. eapply transitive;[unfold query;apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HI|apply pair_monotone;[exact HE|apply reflexive]]]|exact HC]. Defined.
End ArithmeticVariableEnvironmentBounds.
Print Assumptions ArithmeticVariableEnvironmentBounds.head_bound.
