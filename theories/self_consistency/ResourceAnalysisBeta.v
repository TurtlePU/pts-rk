(** Finite transformations of the independent, output-neutral analysis graph.
    The two occurrences retain separate analyses of the SAME original term.
    No result validity or analysis of an erased argument is a premise.
    Inversion inspects only the fixed spine; recovered child analyses are
    reused without induction on either argument proof. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping
  ResourceTypingBeta ResourceTypingExpression ResourceTypingAnalysis.
Import ListNotations.

Module ResourceAnalysisBeta.
Import ResourceTyping.ResourceTyping ResourceTypingAnalysis.ResourceTypingAnalysis.
Module B := ResourceTypingBeta.ResourceTypingBeta.
Module X := ResourceTypingExpression.ResourceTypingExpression.
Module E := CheckerComparisons.CheckerComparisons.

Lemma arguments_one selected n (u:Term nat n) A d G T e :
  Analysis selected n u d G T e ->
  ArgumentAnalysis selected n u (B.one A)(B.one d) G
    (E.Both(X.argument_expression e T A)(E.Truth true)).
Proof.
  intro H;rewrite <-(app_nil_r G);apply analysis_cons;[exact H|constructor].
Qed.
Lemma arguments_two selected n (u:Term nat n) A B d1 d2 G T e D U f :
  Analysis selected n u d1 G T e -> Analysis selected n u d2 D U f ->
  ArgumentAnalysis selected n u (B.two A B)(B.two d1 d2)(G++D)
    (E.Both(X.argument_expression e T A)
      (E.Both(X.argument_expression f U B)(E.Truth true))).
Proof. intros H1 H2;apply analysis_cons;[exact H1|now apply arguments_one]. Qed.

Lemma duplicate_body selected n (j:Fin n) A B R :
  Analysis selected (S n)(B.dup_body j)
    (rapp(rapp(rvar(B.function_type A B R))(B.one(rvar A)))(B.one(rvar B)))
    [(S(fin_number j),B.function_type A B R);(0,A);(0,B)] R
    (E.Both(E.Both(X.type_expression(B.function_type A B R))
      (X.reflexive_argument A))(X.reflexive_argument B)).
Proof.
  eapply analysis_application with
    (G:=[(S(fin_number j),B.function_type A B R);(0,A)])(D:=[(0,B)]).
  - eapply analysis_application with
      (G:=[(S(fin_number j),B.function_type A B R)])(D:=[(0,A)]).
    + exact(analysis_variable selected (S n)(fsucc j)(B.function_type A B R)).
    + apply arguments_one,analysis_variable.
  - apply arguments_one,analysis_variable.
Qed.

Theorem duplicate_input selected n(j:Fin n)(ann u:Term nat n)
  A B R d1 d2 G T e D U f :
  Analysis selected n u d1 G T e -> Analysis selected n u d2 D U f ->
  Analysis selected n(B.dup_redex j ann u)(B.dup_input A B R d1 d2)
    (((fin_number j,B.function_type A B R)::G)++D) R
    (X.duplicate_source A B R T U e f).
Proof.
  intros H1 H2.
  eapply analysis_application with
    (G:=[(fin_number j,B.function_type A B R)])(D:=G++D)(As:=B.two A B).
  - change(Analysis selected n(lam ann(B.dup_body j))
      (rabs(rapp(rapp(rvar(B.function_type A B R))(B.one(rvar A)))(B.one(rvar B))))
      (outer [(S(fin_number j),B.function_type A B R);(0,A);(0,B)])
      (arrow(bound [(S(fin_number j),B.function_type A B R);(0,A);(0,B)])R)
      (E.Both(E.Both(X.type_expression(B.function_type A B R))
        (X.reflexive_argument A))(X.reflexive_argument B))).
    apply analysis_lambda,duplicate_body.
  - now apply arguments_two.
Qed.

Theorem duplicate_output selected n(j:Fin n)(u:Term nat n)
  A B R d1 d2 G T e D U f :
  Analysis selected n u d1 G T e -> Analysis selected n u d2 D U f ->
  Analysis selected n(B.dup_contractum j u)(B.dup_output A B R d1 d2)
    (((fin_number j,B.function_type A B R)::G)++D) R
    (X.duplicate_target A B R T U e f).
Proof.
  intros H1 H2;eapply analysis_application with
    (G:=(fin_number j,B.function_type A B R)::G)(D:=D).
  - eapply analysis_application with
      (G:=[(fin_number j,B.function_type A B R)])(D:=G).
    + apply analysis_variable.
    + now apply arguments_one.
  - now apply arguments_one.
Qed.

(** Exact finite-spine inversion.  The established graph/computation iff is
    used only to identify the two immediate subtraces, not to test truth. *)
Theorem duplicate_output_components selected n(j:Fin n)(u:Term nat n)
  A B R d1 d2 H V q :
  Analysis selected n(B.dup_contractum j u)(B.dup_output A B R d1 d2)H V q ->
  exists G T e D U f,
    Analysis selected n u d1 G T e /\ Analysis selected n u d2 D U f /\
    H=((fin_number j,B.function_type A B R)::G)++D /\ V=R /\
    q=X.duplicate_target A B R T U e f.
Proof.
  intro Ha;apply analysis_exact in Ha.
  unfold B.dup_contractum,B.dup_output in Ha.
  cbn[X.analyse rapp rvar B.function_type arrow B.one rcons rnil
    X.analyse_args fin_number List.app] in Ha.
  destruct(X.analyse selected u d1)as[[[G T]e]|]eqn:H1;[|discriminate].
  cbn in Ha.
  destruct(X.analyse selected u d2)as[[[D U]f]|]eqn:H2;[|discriminate].
  cbn in Ha;rewrite !app_nil_r in Ha;inversion Ha;subst.
  exists G,T,e,D,U,f;repeat split;try reflexivity;now apply analysis_exact.
Qed.
Theorem duplicate_input_components selected n(j:Fin n)(ann u:Term nat n)
  A B R d1 d2 H V q :
  Analysis selected n(B.dup_redex j ann u)(B.dup_input A B R d1 d2)H V q ->
  exists G T e D U f,
    Analysis selected n u d1 G T e /\ Analysis selected n u d2 D U f /\
    H=((fin_number j,B.function_type A B R)::G)++D /\ V=R /\
    q=X.duplicate_source A B R T U e f.
Proof.
  intro Ha;apply analysis_exact in Ha.
  unfold B.dup_redex,B.dup_body,B.dup_input in Ha.
  cbn[X.analyse rapp rabs rvar B.function_type arrow B.one B.two rcons rnil
    X.analyse_args bound outer fin_number List.app] in Ha.
  destruct(X.analyse selected u d1)as[[[G T]e]|]eqn:H1;[|discriminate].
  destruct(X.analyse selected u d2)as[[[D U]f]|]eqn:H2;[|discriminate].
  cbn in Ha;rewrite !app_nil_r in Ha;inversion Ha;subst.
  exists G,T,e,D,U,f;repeat split;try reflexivity;now apply analysis_exact.
Qed.

Theorem contract_duplicate selected n(j:Fin n)(ann u:Term nat n)
  A B R d1 d2 H V q :
  Analysis selected n(B.dup_redex j ann u)(B.dup_input A B R d1 d2)H V q ->
  exists q',Analysis selected n(B.dup_contractum j u)(B.dup_output A B R d1 d2)H V q'
    /\ E.eval q=E.eval q'.
Proof.
  intro Ha;destruct(duplicate_input_components _ _ _ _ _ _ _ _ _ _ _ _ _ Ha)
    as[G[T[e[D[U[f[H1[H2[-> [-> ->]]]]]]]]]].
  exists(X.duplicate_target A B R T U e f);split.
  - exact(duplicate_output selected n j u A B R d1 d2 G T e D U f H1 H2).
  - apply X.duplicate_expression_transport.
Qed.
Theorem expand_duplicate selected n(j:Fin n)(ann u:Term nat n)
  A B R d1 d2 H V q :
  Analysis selected n(B.dup_contractum j u)(B.dup_output A B R d1 d2)H V q ->
  exists q',Analysis selected n(B.dup_redex j ann u)(B.dup_input A B R d1 d2)H V q'
    /\ E.eval q=E.eval q'.
Proof.
  intro Ha;destruct(duplicate_output_components _ _ _ _ _ _ _ _ _ _ _ _ Ha)
    as[G[T[e[D[U[f[H1[H2[-> [-> ->]]]]]]]]]].
  exists(X.duplicate_source A B R T U e f);split.
  - exact(duplicate_input selected n j ann u A B R d1 d2 G T e D U f H1 H2).
  - symmetry;apply X.duplicate_expression_transport.
Qed.

Theorem inverse_parsed_duplicate selected n(j:Fin n)(ann u:Term nat n)
  A B R c expanded H V q :
  B.expand_duplicate A B R c=Some expanded ->
  Analysis selected n(B.dup_contractum j u)c H V q ->
  exists q',Analysis selected n(B.dup_redex j ann u)expanded H V q'
    /\ E.eval q=E.eval q'.
Proof.
  intros Hp Ha;destruct(B.expand_duplicate_exact _ _ _ _ _ Hp)as[d1[d2[-> ->]]].
  now apply expand_duplicate.
Qed.

(** Structural failure agrees as well.  This is different from a present
    analysis whose residual evaluates to false. *)
Theorem duplicate_failure selected n(j:Fin n)(ann u:Term nat n) A B R d1 d2 :
  X.analyse selected(B.dup_redex j ann u)(B.dup_input A B R d1 d2)=None <->
  X.analyse selected(B.dup_contractum j u)(B.dup_output A B R d1 d2)=None.
Proof.
  split;intro Hnone.
  - destruct(X.analyse selected(B.dup_contractum j u)(B.dup_output A B R d1 d2))
      as[[[G T]e]|]eqn:He;[|reflexivity].
    apply analysis_exact in He.
    destruct(expand_duplicate selected n j ann u A B R d1 d2 G T e He)
      as[e' [H _]];apply analysis_exact in H;congruence.
  - destruct(X.analyse selected(B.dup_redex j ann u)(B.dup_input A B R d1 d2))
      as[[[G T]e]|]eqn:He;[|reflexivity].
    apply analysis_exact in He.
    destruct(contract_duplicate selected n j ann u A B R d1 d2 G T e He)
      as[e' [H _]];apply analysis_exact in H;congruence.
Qed.
Theorem inverse_parsed_failure selected n(j:Fin n)(ann u:Term nat n)
  A B R c expanded :
  B.expand_duplicate A B R c=Some expanded ->
  (X.analyse selected(B.dup_redex j ann u)expanded=None <->
   X.analyse selected(B.dup_contractum j u)c=None).
Proof.
  intro Hp;destruct(B.expand_duplicate_exact _ _ _ _ _ Hp)as[d1[d2[-> ->]]].
  apply duplicate_failure.
Qed.

Theorem erase_input selected n(j:Fin n)(ann u:Term nat n) R :
  Analysis selected n(B.erase_redex j ann u)(B.erase_input R)
    [(fin_number j,R)] R (E.Both(X.type_expression R)(E.Truth true)).
Proof.
  eapply analysis_application with (G:=[(fin_number j,R)])(D:=[])(As:=rnil).
  - change(Analysis selected n(lam ann(var(fsucc j)))(rabs(rvar R))
      (outer [(S(fin_number j),R)])(arrow(bound [(S(fin_number j),R)])R)
      (X.type_expression R));apply analysis_lambda,analysis_variable.
  - constructor.
Qed.
Theorem erase_output selected n(j:Fin n)R :
  Analysis selected n(var j)(rvar R)[(fin_number j,R)]R(X.type_expression R).
Proof. constructor. Qed.
Theorem erase_components selected n(j:Fin n)(ann u:Term nat n) R H V q :
  Analysis selected n(B.erase_redex j ann u)(B.erase_input R)H V q ->
  H=[(fin_number j,R)] /\ V=R /\ q=E.Both(X.type_expression R)(E.Truth true).
Proof. intro Ha;apply analysis_exact in Ha;cbn in Ha;inversion Ha;auto. Qed.
Theorem contract_erase selected n(j:Fin n)(ann u:Term nat n) R H V q :
  Analysis selected n(B.erase_redex j ann u)(B.erase_input R)H V q ->
  exists q',Analysis selected n(var j)(rvar R)H V q' /\ E.eval q=E.eval q'.
Proof.
  intro Ha;destruct(erase_components _ _ _ _ _ _ _ _ _ Ha)as[-> [-> ->]].
  eexists;split;[apply erase_output|apply X.erase_expression_transport].
Qed.
Theorem expand_erase selected n(j:Fin n)(ann u:Term nat n) R H V q :
  Analysis selected n(var j)(rvar R)H V q ->
  exists q',Analysis selected n(B.erase_redex j ann u)(B.erase_input R)H V q'
    /\ E.eval q=E.eval q'.
Proof.
  intro Ha;apply analysis_exact in Ha;cbn in Ha;inversion Ha;subst.
  eexists;split;[apply erase_input|symmetry;apply X.erase_expression_transport].
Qed.

Print Assumptions duplicate_input.
Print Assumptions duplicate_output.
Print Assumptions duplicate_input_components.
Print Assumptions duplicate_output_components.
Print Assumptions contract_duplicate.
Print Assumptions expand_duplicate.
Print Assumptions inverse_parsed_duplicate.
Print Assumptions duplicate_failure.
Print Assumptions inverse_parsed_failure.
Print Assumptions contract_erase.
Print Assumptions expand_erase.
End ResourceAnalysisBeta.
