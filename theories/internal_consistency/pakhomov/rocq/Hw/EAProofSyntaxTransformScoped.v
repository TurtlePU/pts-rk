(** Compositional scope guards for the frozen transformation diagrams.
    Each binder is accounted for before its graph is expanded. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAProofSyntaxTable EAProofSyntaxPatterns EAProofSyntaxH EAProofSyntaxHGuards
  EAProofSyntaxTransformConstructors EAProofSyntaxTransformTables
  EAProofSyntaxTransformTerm EAProofSyntaxTransformTermInstances
  EAProofSyntaxTransformFormula EAProofSyntaxTransformRenaming EAProofSyntaxTransformSubstitution.
Unset Implicit Arguments.

Lemma eapt_lift_scoped k n t : scoped_term (n+k) (eapt_lift n t) = scoped_term k t.
Proof. induction n; cbn [eapt_lift Nat.add]; [reflexivity|now rewrite arithmetic_scoped_lift]. Qed.
Lemma eapt_exists_scoped n k cap p : scoped_term k cap = true -> scoped (n+k) p = true ->
  scoped k (eapt_exists n cap p) = true.
Proof.
  revert k cap. induction n; intros k cap Hcap Hp; [exact Hp|].
  apply bounded_exists_scoped; [exact Hcap|]. apply (IHn (S k)).
  - now rewrite arithmetic_scoped_lift.
  - replace (n+S k) with (S n+k) by lia. exact Hp.
Qed.
Lemma eapt_and_scoped k p q : scoped k p = true -> scoped k q = true -> scoped k (And p q) = true.
Proof. intros Hp Hq. cbn [And scoped]. now rewrite Hp, Hq. Qed.
Lemma eapt_or_scoped k p q : scoped k p = true -> scoped k q = true -> scoped k (Or p q) = true.
Proof. intros Hp Hq. cbn [Or scoped]. now rewrite Hp, Hq. Qed.
Lemma eapt_imp_scoped k p q : scoped k p = true -> scoped k q = true -> scoped k (Imp p q) = true.
Proof. intros Hp Hq. cbn [scoped]. now rewrite Hp, Hq. Qed.
Lemma eapt_not_scoped k p : scoped k p = true -> scoped k (Not p) = true.
Proof. exact (fun H => H). Qed.
Lemma eapt_eq_scoped k a b : scoped_term k a = true -> scoped_term k b = true -> scoped k (Eq a b) = true.
Proof. intros Ha Hb. cbn [scoped]. now rewrite Ha, Hb. Qed.
Lemma eapt_le_scoped k a b : scoped_term k a = true -> scoped_term k b = true -> scoped k (le a b) = true.
Proof. intros Ha Hb. cbn [scoped le]. now rewrite Ha, Hb. Qed.

Lemma eapt_pform_scoped p k a b f c : scoped_term k a = true -> scoped_term k b = true ->
  scoped_term k f = true -> scoped_term k c = true -> scoped k (eapt_pform p a b f c) = true.
Proof. intros Ha Hb Hf Hc. apply eap_pattern_scoped; [intros [|i]|intro i|]; assumption. Qed.
Lemma eapt_selected2_scoped k table C x y : scoped_term k table = true -> scoped_term k C = true ->
  scoped_term k x = true -> scoped_term k y = true -> scoped k (eapt_selected2 table C x y) = true.
Proof. intros Ht HC Hx Hy. apply eap_selected_scoped; [exact Ht|].
  cbn [eapt_pair_term scoped_term add mul succ]. now rewrite HC,Hx,Hy. Qed.
Lemma eapt_selected3_scoped k table C d x y : scoped_term k table = true -> scoped_term k C = true ->
  scoped_term k d = true -> scoped_term k x = true -> scoped_term k y = true ->
  scoped k (eapt_selected3 table C d x y) = true.
Proof. intros Ht HC Hd Hx Hy. apply eap_selected_scoped; [exact Ht|].
  cbn [eapt_triple_term eapt_pair_term scoped_term add mul succ]. now rewrite HC,Hd,Hx,Hy. Qed.
Lemma eapt_apply_scoped k R r d n o : scoped 4 R = true ->
  scoped_term k r = true -> scoped_term k d = true -> scoped_term k n = true -> scoped_term k o = true ->
  scoped k (eapt_apply R r d n o) = true.
Proof. intros HR Hr Hd Hn Ho. apply (scoped_subst 4 k); [intros [|[|[|i]]] _; assumption|exact HR]. Qed.

Local Ltac eapt_scope := repeat first
  [assumption
  | match goal with
    | |- scoped _ (eapt_pform _ _ _ _ _) = true => apply eapt_pform_scoped
    | |- scoped _ (eapt_selected2 _ _ _ _) = true => apply eapt_selected2_scoped
    | |- scoped _ (eapt_selected3 _ _ _ _ _) = true => apply eapt_selected3_scoped
    | |- scoped _ (eapt_apply _ _ _ _ _) = true => apply eapt_apply_scoped
    | |- scoped _ (eapt_exists _ _ _) = true => apply eapt_exists_scoped
    | |- scoped _ (bounded_exists _ _) = true => apply bounded_exists_scoped
    | |- scoped _ (bounded_forall _ _) = true => apply bounded_forall_scoped
    | |- scoped _ (And _ _) = true => apply eapt_and_scoped
    | |- scoped _ (Or _ _) = true => apply eapt_or_scoped
    | |- scoped _ (Imp _ _) = true => apply eapt_imp_scoped
    | |- scoped _ (Not _) = true => apply eapt_not_scoped
    | |- scoped _ (Eq _ _) = true => apply eapt_eq_scoped
    | |- scoped _ (le _ _) = true => apply eapt_le_scoped
    end
  | progress rewrite ?eapt_lift_scoped, ?arithmetic_scoped_lift
  | progress cbn [scoped_term eapt_lift zero one succ exp2 add mul eapt_square_term eapt_cube_term Nat.add]
  | match goal with |- _ && _ = true => apply andb_true_iff; split end
  | reflexivity
  | apply Nat.ltb_lt; lia].

Theorem eapt_term_step_scoped k R r d table C x y : scoped 4 R = true ->
  scoped_term k r = true -> scoped_term k d = true -> scoped_term k table = true ->
  scoped_term k C = true -> scoped_term k x = true -> scoped_term k y = true ->
  scoped k (eapt_term_step_formula R r d table C x y) = true.
Proof.
  intros. unfold eapt_term_step_formula, eapt_term_var_case, eapt_term_const_case,
    eapt_term_unary_case, eapt_term_binary_case. eapt_scope.
Qed.

Theorem eapt_term_graph_scoped k R r d x y : scoped 4 R = true ->
  scoped_term k r = true -> scoped_term k d = true -> scoped_term k x = true -> scoped_term k y = true ->
  scoped k (eapt_term_graph R r d x y) = true.
Proof.
  intros. unfold eapt_term_graph. repeat first
    [match goal with |- scoped _ (eapt_term_step_formula _ _ _ _ _ _ _) = true =>
       apply eapt_term_step_scoped end |progress eapt_scope].
Qed.

Theorem eapt_lift_term_scoped k amount source output : scoped_term k amount = true ->
  scoped_term k source = true -> scoped_term k output = true ->
  scoped k (eapt_lift_term_formula amount source output) = true.
Proof. intros. apply eapt_term_graph_scoped; assumption || reflexivity. Qed.
Theorem eapt_ren_term_scoped k cutoff source output : scoped_term k cutoff = true ->
  scoped_term k source = true -> scoped_term k output = true ->
  scoped k (eapt_ren_term_formula cutoff source output) = true.
Proof. intros. apply eapt_term_graph_scoped; assumption || reflexivity. Qed.
Theorem eapt_raw_term_scoped k source : scoped_term k source = true ->
  scoped k (eapt_raw_term_formula source) = true.
Proof. intro H. apply eapt_lift_term_scoped; assumption || reflexivity. Qed.

Lemma eapt_formula_child_scoped terms k R r d table C x y : scoped 4 R = true ->
  scoped_term k r = true -> scoped_term k d = true -> scoped_term k table = true ->
  scoped_term k C = true -> scoped_term k x = true -> scoped_term k y = true ->
  scoped k (eapt_formula_child terms R r d table C x y) = true.
Proof. intros. destruct terms; [now apply eapt_term_graph_scoped |now apply eapt_selected3_scoped]. Qed.
Lemma eapt_formula_binary_scoped terms p k R r d table C x y : scoped 4 R = true ->
  scoped_term k r = true -> scoped_term k d = true -> scoped_term k table = true ->
  scoped_term k C = true -> scoped_term k x = true -> scoped_term k y = true ->
  scoped k (eapt_formula_binary_case terms p R r d table C x y) = true.
Proof.
  intros. unfold eapt_formula_binary_case. repeat first
    [match goal with |- scoped _ (eapt_formula_child _ _ _ _ _ _ _ _) = true =>
       apply eapt_formula_child_scoped end |progress eapt_scope].
Qed.
Lemma eapt_formula_unary_scoped binder p k table C d x y :
  scoped_term k table = true -> scoped_term k C = true -> scoped_term k d = true ->
  scoped_term k x = true -> scoped_term k y = true ->
  scoped k (eapt_formula_unary_case binder p table C d x y) = true.
Proof. intros. unfold eapt_formula_unary_case. destruct binder; cbn [eapt_next_depth]; eapt_scope. Qed.
Lemma eapt_formula_step_scoped k R r d table C x y : scoped 4 R = true ->
  scoped_term k r = true -> scoped_term k d = true -> scoped_term k table = true ->
  scoped_term k C = true -> scoped_term k x = true -> scoped_term k y = true ->
  scoped k (eapt_formula_step_formula R r d table C x y) = true.
Proof.
  intros. unfold eapt_formula_step_formula. repeat first
    [match goal with
     | |- scoped _ (eapt_formula_binary_case _ _ _ _ _ _ _ _ _) = true => apply eapt_formula_binary_scoped
     | |- scoped _ (eapt_formula_unary_case _ _ _ _ _ _ _) = true => apply eapt_formula_unary_scoped
     end |progress eapt_scope].
Qed.
Lemma eapt_formula_diagram_scoped k R r d x y : scoped 4 R = true ->
  scoped_term k r = true -> scoped_term k d = true -> scoped_term k x = true -> scoped_term k y = true ->
  scoped k (eapt_formula_diagram_formula R r d x y) = true.
Proof.
  intros. unfold eapt_formula_diagram_formula. repeat first
    [match goal with |- scoped _ (eapt_formula_step_formula _ _ _ _ _ _ _) = true =>
       apply eapt_formula_step_scoped end |progress eapt_scope].
Qed.
Theorem eapt_formula_graph_scoped k R r d x y : scoped 4 R = true ->
  scoped_term k r = true -> scoped_term k d = true -> scoped_term k x = true -> scoped_term k y = true ->
  scoped k (eapt_formula_graph R r d x y) = true.
Proof. intros. apply eapt_and_scoped; [now apply eap_h_diagram_scoped|now apply eapt_formula_diagram_scoped]. Qed.
Theorem eapt_ren_formula_scoped k cutoff source output : scoped_term k cutoff = true ->
  scoped_term k source = true -> scoped_term k output = true ->
  scoped k (eapt_ren_formula cutoff source output) = true.
Proof. intros. apply eapt_formula_graph_scoped; assumption || reflexivity. Qed.
Theorem eapt_subst0_scoped k replacement source output : scoped_term k replacement = true ->
  scoped_term k source = true -> scoped_term k output = true ->
  scoped k (eapt_subst0_formula replacement source output) = true.
Proof. intros. apply eapt_and_scoped; [now apply eapt_raw_term_scoped|].
  apply eapt_formula_graph_scoped; assumption || reflexivity. Qed.

Print Assumptions eapt_term_graph_scoped.
Print Assumptions eapt_lift_term_scoped.
Print Assumptions eapt_ren_formula_scoped.
Print Assumptions eapt_subst0_scoped.
