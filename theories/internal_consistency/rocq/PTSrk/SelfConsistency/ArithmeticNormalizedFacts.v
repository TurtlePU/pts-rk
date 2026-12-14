(** Guarded facts and exact opcode inversion of the literal auxiliary program.
    Model existence does not supply source coverage or typing preservation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticNormalizedProgram.
Module ArithmeticNormalizedFacts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Definition model V R m T n:=least (operator program (shift_term V) (shift_term R) (shift_term m)) T n.
Definition fact T n op xs:=ArithmeticCheckerFacts.fact T n (slot op) xs.
Lemma model_rename V R m T n f : rename_formula f (model V R m T n)=
  model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma fact_rename T n op xs f : rename_formula f (fact T n op xs)=
  fact (rename_term f T) (rename_term f n) op (map (rename_term f) xs).
Proof. apply ArithmeticCheckerFacts.fact_rename. Qed.
Lemma fact_bounded T n op xs : bounded (fact T n op xs).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Ltac build_selection:=lazymatch goal with
| |-plan _ [] []=>apply done
| |-plan _ (?r::?P) (?s::?Q)=>
  tryif constr_eq r s then (apply keep;build_selection)
  else (eapply discard;[reflexivity|discriminate|build_selection])
| |-plan _ (_::_) []=>eapply discard;[reflexivity|discriminate|build_selection]
end.
Definition selection op : plan (slot op) program (selected op).
Proof. destruct op;unfold program,all_operations,selected;cbn [map concat List.app];build_selection. Defined.
Definition invert G op V R m T n xs (HL:derives G (model V R m T n))
  (HF:derives G (fact T n op xs)) : derives G (program_at (selected op) V R m T n (query op xs)).
Proof. eapply prune;[apply selection|].
  eapply member_instance;[exact HL|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition cases G op V R m T n xs B (D:branches (selected op) G V R m T n (query op xs) B)
  (HL:derives G (model V R m T n)) (HF:derives G (fact T n op xs)) : derives G B.
Proof. eapply run;[exact D|eapply invert;[exact HL|exact HF]]. Defined.
End ArithmeticNormalizedFacts.
Print Assumptions ArithmeticNormalizedFacts.selection.
Print Assumptions ArithmeticNormalizedFacts.invert.
Print Assumptions ArithmeticNormalizedFacts.cases.
