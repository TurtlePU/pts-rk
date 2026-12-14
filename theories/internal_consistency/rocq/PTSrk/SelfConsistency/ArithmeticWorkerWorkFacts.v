(** The actual counted-worker least graph and bounded EA construction.
    Its external table is the original hereditary worker model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticWorkerWorkProgram ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.
Module ArithmeticWorkerWorkFacts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram.
Definition model V R m T n:=least (operator program (shift_term V) (shift_term R) (shift_term m)) T n.
Definition fact T n op xs w:=ArithmeticCheckerFacts.fact T n (slot op) (xs++[w]).
Lemma model_rename V R m T n f : rename_formula f (model V R m T n)=
  model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_bounded V R m T n : bounded (model V R m T n).
Proof. apply ArithmeticLeastModelSubstitution.least_bounded,operator_bounded. Qed.
Lemma model_subst V R m T n f : subst_formula f (model V R m T n)=
 model (subst_term f V) (subst_term f R) (subst_term f m) (subst_term f T) (subst_term f n).
Proof. unfold model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma fact_rename T n op xs w f : rename_formula f (fact T n op xs w)=
  fact (rename_term f T) (rename_term f n) op (map (rename_term f) xs) (rename_term f w).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename,map_app;reflexivity. Qed.
Lemma fact_bounded T n op xs w : bounded (fact T n op xs w).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_subst T n op xs w f : subst_formula f (fact T n op xs w)=
 fact (subst_term f T) (subst_term f n) op (map (subst_term f) xs) (subst_term f w).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst,map_app;reflexivity. Qed.
Ltac build_selection:=lazymatch goal with
| |-plan _ [] []=>apply done
| |-plan _ (?r::?P) (?s::?Q)=>
  tryif constr_eq r s then (apply keep;build_selection)
  else (eapply discard;[reflexivity|discriminate|build_selection])
| |-plan _ (_::_) []=>eapply discard;[reflexivity|discriminate|build_selection]
end.
Definition selection op : plan (slot op) program (selected op).
Proof. destruct op;unfold program,all_operations,selected;cbn [map concat List.app];build_selection. Defined.
Definition invert G op V R m T n xs w (HL:derives G (model V R m T n))
  (HF:derives G (fact T n op xs w)) : derives G (program_at (selected op) V R m T n (query op xs w)).
Proof. eapply prune;[apply selection|].
  eapply member_instance;[exact HL|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition cases G op V R m T n xs w B (D:branches (selected op) G V R m T n (query op xs w) B)
  (HL:derives G (model V R m T n)) (HF:derives G (fact T n op xs w)) : derives G B.
Proof. eapply run;[exact D|eapply invert;[exact HL|exact HF]]. Defined.
Definition exists_model G V R m n : derives G (BEx (capacity n)
  (model (shift_term V) (shift_term R) (shift_term m) (Var 0) (shift_term n))).
Proof.
  pose proof (ArithmeticFiniteLeastRelation.construct_least G
    (operator program (shift_term V) (shift_term R) (shift_term m)) n
    (operator_bounded _ _ _ _)) as H.
  unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
End ArithmeticWorkerWorkFacts.
Print Assumptions ArithmeticWorkerWorkFacts.selection.
Print Assumptions ArithmeticWorkerWorkFacts.invert.
Print Assumptions ArithmeticWorkerWorkFacts.cases.
Print Assumptions ArithmeticWorkerWorkFacts.exists_model.
