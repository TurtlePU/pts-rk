(** External specification of the three-occurrence, one-binder gate.
    Each occurrence retains its own analysis, context, type and residual,
    including rejecting residuals. The annotation is transformed literally
    by the original beta step. Native structural-driver realization is a
    separate obligation; these propositions do not provide that realization. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping
  ResourceTypingBeta ResourceTypingExpression ResourceTypingAnalysis
  ResourceAnalysisBeta ResourceAnalysisBinderBeta ResourceAnalysisShift.
Import ListNotations.

Module ResourceAnalysisTripleBeta.
Import ResourceTyping.ResourceTyping ResourceTypingExpression.ResourceTypingExpression
  ResourceTypingAnalysis.ResourceTypingAnalysis CheckerComparisons.CheckerComparisons.
Import ResourceTypingBeta.ResourceTypingBeta.

Definition empty_arrow B := arrow rnil B.
Definition function_type A B C R := arrow(one A)(arrow(one(empty_arrow B))(arrow(one C)R)).
Definition three A B C := rcons A(rcons B(one C)).
Definition body_proof A B C R :=
  rapp(rapp(rapp(rvar(function_type A B C R))(one(rvar A)))
    (one(rabs(rvar B))))(one(rvar C)).
Definition input_proof A B C R d1 d2 d3 :=
  rapp(rabs(body_proof A B C R))(three d1 d2 d3).
Definition output_proof A B C R d1 d2 d3 :=
  rapp(rapp(rapp(rvar(function_type A B C R))(one d1))(one(rabs d2)))(one d3).
Definition middle_reflexive B :=
  Both(Both(type_expression B)(Compare(empty_arrow B)(empty_arrow B)))(Truth true).
Definition body_expression A B C R :=
  Both(Both(Both(type_expression(function_type A B C R))(reflexive_argument A))
    (middle_reflexive B))(reflexive_argument C).
Definition source_expression A B C R T1 T2 T3 e1 e2 e3 :=
  Both(body_expression A B C R)
    (Both(argument_expression e1 T1 A)
      (Both(argument_expression e2 T2 B)(Both(argument_expression e3 T3 C)(Truth true)))).
Definition target_expression A B C R T1 T2 T3 e1 e2 e3 :=
  Both(Both(Both(type_expression(function_type A B C R))
    (Both(argument_expression e1 T1 A)(Truth true)))
    (Both(argument_expression e2(empty_arrow T2)(empty_arrow B))(Truth true)))
    (Both(argument_expression e3 T3 C)(Truth true)).

Lemma arguments_three selected n(u:Term nat n) A B C d1 d2 d3
  G1 T1 e1 G2 T2 e2 G3 T3 e3 :
  Analysis selected n u d1 G1 T1 e1 ->
  Analysis selected n u d2 G2 T2 e2 ->
  Analysis selected n u d3 G3 T3 e3 ->
  ArgumentAnalysis selected n u(three A B C)(three d1 d2 d3)(G1++(G2++G3))
    (Both(argument_expression e1 T1 A)
      (Both(argument_expression e2 T2 B)(Both(argument_expression e3 T3 C)(Truth true)))).
Proof.
  intros H1 H2 H3;apply analysis_cons;[exact H1|].
  apply analysis_cons;[exact H2|].
  now apply ResourceAnalysisBeta.ResourceAnalysisBeta.arguments_one.
Qed.

Lemma body_analysis selected n(j:Fin n) A B C R :
  Analysis selected(S n)(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.body(var j))
    (body_proof A B C R)
    [(S(fin_number j),function_type A B C R);(0,A);(0,B);(0,C)] R
    (body_expression A B C R).
Proof.
  unfold ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.body,body_proof,body_expression.
  change(shift(@var nat n j))with(@var nat(S n)(fsucc j)).
  eapply analysis_application with
    (G:=[(S(fin_number j),function_type A B C R);(0,A);(0,B)])(D:=[(0,C)]).
  - eapply analysis_application with
      (G:=[(S(fin_number j),function_type A B C R);(0,A)])(D:=[(0,B)]).
    + eapply analysis_application with
        (G:=[(S(fin_number j),function_type A B C R)])(D:=[(0,A)]).
      * apply analysis_variable.
      * apply ResourceAnalysisBeta.ResourceAnalysisBeta.arguments_one,analysis_variable.
    + unfold middle_reflexive.
      apply ResourceAnalysisBeta.ResourceAnalysisBeta.arguments_one.
      change(Analysis selected(S n)(lam(var fzero)(var(fsucc fzero)))
        (rabs(rvar B))(outer[(1,B)])(arrow(bound[(1,B)])B)(type_expression B)).
      apply analysis_lambda,analysis_variable.
  - apply ResourceAnalysisBeta.ResourceAnalysisBeta.arguments_one,analysis_variable.
Qed.

Theorem input_analysis selected n(j:Fin n)(ann u:Term nat n) A B C R d1 d2 d3
  G1 T1 e1 G2 T2 e2 G3 T3 e3 :
  Analysis selected n u d1 G1 T1 e1 -> Analysis selected n u d2 G2 T2 e2 ->
  Analysis selected n u d3 G3 T3 e3 ->
  Analysis selected n(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex ann(var j)u)
    (input_proof A B C R d1 d2 d3)
    ((fin_number j,function_type A B C R)::(G1++(G2++G3))) R
    (source_expression A B C R T1 T2 T3 e1 e2 e3).
Proof.
  intros H1 H2 H3;unfold ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex,
    input_proof,source_expression.
  eapply analysis_application with(G:=[(fin_number j,function_type A B C R)])
    (D:=G1++(G2++G3))(As:=three A B C).
  - change(Analysis selected n
      (lam ann(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.body(var j)))
      (rabs(body_proof A B C R))
      (outer[(S(fin_number j),function_type A B C R);(0,A);(0,B);(0,C)])
      (arrow(bound[(S(fin_number j),function_type A B C R);(0,A);(0,B);(0,C)])R)
      (body_expression A B C R)).
    apply analysis_lambda,body_analysis.
  - now apply arguments_three.
Qed.

Theorem output_analysis selected n(j:Fin n)(u:Term nat n) A B C R d1 d2 d3
  G1 T1 e1 G2 T2 e2 G3 T3 e3 :
  Analysis selected n u d1 G1 T1 e1 -> Analysis selected n u d2 G2 T2 e2 ->
  Analysis selected n u d3 G3 T3 e3 ->
  Analysis selected n(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum(var j)u)
    (output_proof A B C R d1 d2 d3)
    ((fin_number j,function_type A B C R)::(G1++(G2++G3))) R
    (target_expression A B C R T1 T2 T3 e1 e2 e3).
Proof.
  intros H1 H2 H3;unfold ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum,
    output_proof,target_expression.
  rewrite app_assoc.
  eapply analysis_application with
    (G:=(fin_number j,function_type A B C R)::(G1++G2))(D:=G3).
  - eapply analysis_application with
      (G:=(fin_number j,function_type A B C R)::G1)(D:=G2).
    + eapply analysis_application with
        (G:=[(fin_number j,function_type A B C R)])(D:=G1).
      * apply analysis_variable.
      * now apply ResourceAnalysisBeta.ResourceAnalysisBeta.arguments_one.
    + apply ResourceAnalysisBeta.ResourceAnalysisBeta.arguments_one.
      now apply ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.shifted_argument_lambda.
  - now apply ResourceAnalysisBeta.ResourceAnalysisBeta.arguments_one.
Qed.

Lemma empty_arrow_comparison T B :
  CheckerComparisons.CheckerComparisons.code_eqb(empty_arrow T)(empty_arrow B)=
  CheckerComparisons.CheckerComparisons.code_eqb T B.
Proof. reflexivity. Qed.

Theorem expression_transport A B C R T1 T2 T3 e1 e2 e3 :
  eval(source_expression A B C R T1 T2 T3 e1 e2 e3)=
  eval(target_expression A B C R T1 T2 T3 e1 e2 e3).
Proof.
  unfold source_expression,target_expression,body_expression,middle_reflexive,
    reflexive_argument,argument_expression.
  cbn[eval];rewrite !code_eqb_reflexive,empty_arrow_comparison.
  cbn[type_expression types_expression function_type empty_arrow arrow one rcons rnil eval].
  destruct(eval(type_expression A)),(eval(type_expression B)),
    (eval(type_expression C)),(eval(type_expression R));cbn;try reflexivity.
  now rewrite !andb_true_r,!andb_assoc.
Qed.

(** Fixed-spine observers recover all three analyses independently, even if
    two proof codes happen to be equal. They do not inspect those subproofs. *)
Theorem input_components selected n(j:Fin n)(ann u:Term nat n)
  A B C R d1 d2 d3 H V q :
  Analysis selected n(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex ann(var j)u)
    (input_proof A B C R d1 d2 d3)H V q ->
  exists G1 T1 e1 G2 T2 e2 G3 T3 e3,
    Analysis selected n u d1 G1 T1 e1 /\ Analysis selected n u d2 G2 T2 e2 /\
    Analysis selected n u d3 G3 T3 e3 /\
    H=(fin_number j,function_type A B C R)::(G1++(G2++G3)) /\ V=R /\
    q=source_expression A B C R T1 T2 T3 e1 e2 e3.
Proof.
  intro Ha;apply analysis_exact in Ha.
  unfold ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex,
    ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.body,input_proof,body_proof in Ha.
  cbn[shift rename]in Ha.
  cbn[analyse rapp rabs rvar function_type empty_arrow arrow one three rcons rnil
    analyse_args bound outer fin_number List.app]in Ha.
  destruct(analyse selected u d1)as[[[G1 T1]e1]|]eqn:H1;[|discriminate].
  cbn in Ha.
  destruct(analyse selected u d2)as[[[G2 T2]e2]|]eqn:H2;[|discriminate].
  cbn in Ha.
  destruct(analyse selected u d3)as[[[G3 T3]e3]|]eqn:H3;[|discriminate].
  cbn in Ha;rewrite !app_nil_r in Ha;inversion Ha;subst.
  exists G1,T1,e1,G2,T2,e2,G3,T3,e3;repeat split;try reflexivity;now apply analysis_exact.
Qed.

Theorem output_components selected n(j:Fin n)(u:Term nat n)
  A B C R d1 d2 d3 H V q :
  Analysis selected n(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum(var j)u)
    (output_proof A B C R d1 d2 d3)H V q ->
  exists G1 T1 e1 G2 T2 e2 G3 T3 e3,
    Analysis selected n u d1 G1 T1 e1 /\ Analysis selected n u d2 G2 T2 e2 /\
    Analysis selected n u d3 G3 T3 e3 /\
    H=(fin_number j,function_type A B C R)::(G1++(G2++G3)) /\ V=R /\
    q=target_expression A B C R T1 T2 T3 e1 e2 e3.
Proof.
  intro Ha;apply analysis_exact in Ha.
  unfold ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum,output_proof in Ha.
  cbn[analyse rapp rabs rvar function_type empty_arrow arrow one rcons rnil
    analyse_args fin_number List.app]in Ha.
  destruct(analyse selected u d1)as[[[G1 T1]e1]|]eqn:H1;[|discriminate].
  cbn in Ha.
  pose proof(ResourceAnalysisShift.ResourceAnalysisShift.analyse_shift selected 0 n u d2)as Hlift.
  rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_term_zero in Hlift.
  assert(Hlift' : X.analyse selected(shift u)d2=
    option_map(ResourceAnalysisShift.ResourceAnalysisShift.map_result
      (ResourceAnalysisShift.ResourceAnalysisShift.shift_index 0))(X.analyse selected u d2))
    by exact Hlift.
  rewrite Hlift' in Ha.
  destruct(analyse selected u d2)as[[[G2 T2]e2]|]eqn:H2;[|discriminate].
  cbn[option_map ResourceAnalysisShift.ResourceAnalysisShift.map_result]in Ha.
  change(ResourceAnalysisShift.ResourceAnalysisShift.map_context
    (ResourceAnalysisShift.ResourceAnalysisShift.shift_index 0)G2)
    with(ResourceAnalysisShift.ResourceAnalysisShift.shift_context 0 G2)in Ha.
  rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_bound,
    ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_outer in Ha.
  cbn in Ha.
  destruct(analyse selected u d3)as[[[G3 T3]e3]|]eqn:H3;[|discriminate].
  cbn in Ha;rewrite !app_nil_r,<-app_assoc in Ha;inversion Ha;subst.
  exists G1,T1,e1,G2,T2,e2,G3,T3,e3;repeat split;try reflexivity;now apply analysis_exact.
Qed.

Theorem contract_triple selected n(j:Fin n)(ann u:Term nat n)
  A B C R d1 d2 d3 H V q :
  Analysis selected n(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex ann(var j)u)
    (input_proof A B C R d1 d2 d3)H V q ->
  exists q',Analysis selected n(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum(var j)u)
    (output_proof A B C R d1 d2 d3)H V q' /\ eval q=eval q'.
Proof.
  intro Ha;destruct(input_components _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha)
    as[G1[T1[e1[G2[T2[e2[G3[T3[e3[H1[H2[H3[-> [-> ->]]]]]]]]]]]]]].
  exists(target_expression A B C R T1 T2 T3 e1 e2 e3);split.
  - now apply output_analysis.
  - apply expression_transport.
Qed.

Theorem expand_triple selected n(j:Fin n)(ann u:Term nat n)
  A B C R d1 d2 d3 H V q :
  Analysis selected n(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum(var j)u)
    (output_proof A B C R d1 d2 d3)H V q ->
  exists q',Analysis selected n(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex ann(var j)u)
    (input_proof A B C R d1 d2 d3)H V q' /\ eval q=eval q'.
Proof.
  intro Ha;destruct(output_components _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha)
    as[G1[T1[e1[G2[T2[e2[G3[T3[e3[H1[H2[H3[-> [-> ->]]]]]]]]]]]]]].
  exists(source_expression A B C R T1 T2 T3 e1 e2 e3);split.
  - now apply input_analysis.
  - symmetry;apply expression_transport.
Qed.

(** Shape failure is separate from a present analysis evaluating to false. *)
Theorem failure_agreement selected n(j:Fin n)(ann u:Term nat n)
  A B C R d1 d2 d3 :
  analyse selected(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex ann(var j)u)
    (input_proof A B C R d1 d2 d3)=None <->
  analyse selected(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum(var j)u)
    (output_proof A B C R d1 d2 d3)=None.
Proof.
  split;intro Hnone.
  - destruct(analyse selected(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum(var j)u)
      (output_proof A B C R d1 d2 d3))as[[[H V]q]|]eqn:He;[|reflexivity].
    apply analysis_exact in He.
    destruct(expand_triple selected n j ann u A B C R d1 d2 d3 H V q He)as[q'[Hp _]].
    apply analysis_exact in Hp;congruence.
  - destruct(analyse selected(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex ann(var j)u)
      (input_proof A B C R d1 d2 d3))as[[[H V]q]|]eqn:He;[|reflexivity].
    apply analysis_exact in He.
    destruct(contract_triple selected n j ann u A B C R d1 d2 d3 H V q He)as[q'[Hp _]].
    apply analysis_exact in Hp;congruence.
Qed.

Theorem checker_agreement selected n(j:Fin n)(ann u:Term nat n)
  A B C R d1 d2 d3 :
  infer selected(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex ann(var j)u)
    (input_proof A B C R d1 d2 d3)=
  infer selected(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.contractum(var j)u)
    (output_proof A B C R d1 d2 d3).
Proof.
  rewrite !analyse_exact.
  destruct(analyse selected(ResourceAnalysisBinderBeta.ResourceAnalysisBinderBeta.redex ann(var j)u)
    (input_proof A B C R d1 d2 d3))as[[[H V]q]|]eqn:He.
  - apply analysis_exact in He.
    destruct(contract_triple selected n j ann u A B C R d1 d2 d3 H V q He)as[q'[Hp Eq]].
    apply analysis_exact in Hp;rewrite Hp;unfold execute;now rewrite Eq.
  - apply(proj1(failure_agreement selected n j ann u A B C R d1 d2 d3))in He.
    now rewrite He.
Qed.
End ResourceAnalysisTripleBeta.
Print Assumptions ResourceAnalysisTripleBeta.input_analysis.
Print Assumptions ResourceAnalysisTripleBeta.output_analysis.
Print Assumptions ResourceAnalysisTripleBeta.expression_transport.
Print Assumptions ResourceAnalysisTripleBeta.contract_triple.
Print Assumptions ResourceAnalysisTripleBeta.expand_triple.
Print Assumptions ResourceAnalysisTripleBeta.failure_agreement.
Print Assumptions ResourceAnalysisTripleBeta.checker_agreement.
