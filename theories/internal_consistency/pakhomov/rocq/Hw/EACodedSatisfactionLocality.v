(** The literal H truth clauses read only strictly earlier code rows.
    No parsing uniqueness is needed for this locality fact. *)
From Stdlib Require Import Arith.PeanoNat.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax
  EANativeEvalTactics EAAckermannSyntax EAProofSyntaxHConstructors
  EACodedSatisfactionRowsSyntax EACodedSatisfactionTruthRows EACodedSatisfactionAccess EACodedSatisfactionTruncationSyntax.
Unset Implicit Arguments.

Lemma ecs_lift_zero t : ecs_lift 0 t = t.
Proof. unfold ecs_lift. apply ren_term_id. Qed.
Lemma ecs_lift_succ k t : ecs_lift (S k) t = ren_term S (ecs_lift k t).
Proof. unfold ecs_lift. rewrite ren_term_comp. reflexivity. Qed.
Local Ltac ecs_eval A := repeat rewrite ecs_lift_succ; rewrite ?ecs_lift_zero; enc_eval A.

Lemma ecs_truth_row_template_ren f : ren f ecs_truth_row_template =
  ecs_truth_row_formula (Var (f 2)) (Var (f 3)) (Var (f 4)) (Var (f 5))
    (Var (f 6)) (Var (f 1)) (Var (f 0)).
Proof. reflexivity. Qed.

Lemma ecs_and_guard (G P Q : Prop) : (G -> (P <-> Q)) -> (G /\ P <-> G /\ Q).
Proof. intro H. split; intros [HG HP]; split; [exact HG|apply H; assumption|exact HG|apply H; assumption]. Qed.
Lemma ecs_imp_guard (G P Q : Prop) : (G -> (P <-> Q)) -> ((G -> P) <-> (G -> Q)).
Proof. intro H. split; intros HP HG; apply H; auto. Qed.
Lemma ecs_exists_guard {X : Type} (G P Q : X -> Prop) :
  (forall x, G x -> (P x <-> Q x)) ->
  ((exists x, G x /\ P x) <-> (exists x, G x /\ Q x)).
Proof. intro H. split; intros [x [HG HP]]; exists x; split; [exact HG|apply H; assumption|exact HG|apply H; assumption]. Qed.
Lemma ecs_forall_guard {X : Type} (G P Q : X -> Prop) :
  (forall x, G x -> (P x <-> Q x)) ->
  ((forall x, G x -> P x) <-> (forall x, G x -> Q x)).
Proof. intro H. split; intros HP x HG; apply H; auto. Qed.

Section Locality.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Opaque ecs_truth_formula eap_h_imp_formula eap_h_not_formula eap_h_all_formula.
Local Opaque ecs_typed_unary_formula ecs_typed_binary_formula ecs_truncated_push_formula.

Lemma ecs_imp_truth_local rho tcap ts tt tu tc ta cap stride T U code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt T -> er_term_denote M rho tu U ->
  er_term_denote M rho tc code -> er_term_denote M rho ta assignment ->
  ~ er_order M stride assignment ->
  (forall child a, ~ er_order M code child -> ~ er_order M stride a ->
    (ecs_truth M T stride child a <-> ecs_truth M U stride child a)) ->
  (er_formula_denote M rho (ecs_imp_truth_formula tcap ts tt tc ta) <->
   er_formula_denote M rho (ecs_imp_truth_formula tcap ts tu tc ta)).
Proof.
  intros Hcap Hs HT HU Hc Ha Hsmall Hlocal.
  rewrite !(ecs_imp_row_denote M classic HM) by ecs_eval A.
  unfold ecs_imp_row. apply ecs_exists_guard; intros a Ha'.
  apply ecs_exists_guard; intros b Hb'.
  apply ecs_and_guard; intro Hca. apply ecs_and_guard; intro Hcb.
  apply and_iff_compat_l.
  now rewrite (Hlocal a assignment Hca Hsmall), (Hlocal b assignment Hcb Hsmall).
Qed.

Lemma ecs_not_truth_local rho tcap ts tt tu tc ta cap stride T U code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt T -> er_term_denote M rho tu U ->
  er_term_denote M rho tc code -> er_term_denote M rho ta assignment ->
  ~ er_order M stride assignment ->
  (forall child a, ~ er_order M code child -> ~ er_order M stride a ->
    (ecs_truth M T stride child a <-> ecs_truth M U stride child a)) ->
  (er_formula_denote M rho (ecs_not_truth_formula tcap ts tt tc ta) <->
   er_formula_denote M rho (ecs_not_truth_formula tcap ts tu tc ta)).
Proof.
  intros Hcap Hs HT HU Hc Ha Hsmall Hlocal.
  rewrite !(ecs_not_row_denote M classic HM) by ecs_eval A.
  unfold ecs_not_row. apply ecs_exists_guard; intros child Hchild.
  apply ecs_and_guard; intro Hless. apply and_iff_compat_l.
  now rewrite (Hlocal child assignment Hless Hsmall).
Qed.

Lemma ecs_all_truth_local rho tcap tD ts tt tu tc ta cap D stride T U code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt T -> er_term_denote M rho tu U ->
  er_term_denote M rho tc code -> er_term_denote M rho ta assignment ->
  (forall child a, ~ er_order M code child -> ~ er_order M stride a ->
    (ecs_truth M T stride child a <-> ecs_truth M U stride child a)) ->
  (er_formula_denote M rho (ecs_all_truth_formula tcap tD ts tt tc ta) <->
   er_formula_denote M rho (ecs_all_truth_formula tcap tD ts tu tc ta)).
Proof.
  intros Hcap HD Hs HT HU Hc Ha Hlocal.
  rewrite !(ecs_all_row_denote M classic HM) by ecs_eval A.
  unfold ecs_all_row. apply ecs_exists_guard; intros child Hchild.
  apply ecs_and_guard; intro Hless. apply and_iff_compat_l.
  apply ecs_forall_guard; intros x Hx. apply ecs_imp_guard; intro Hstrict.
  apply ecs_exists_guard; intros b Hb. apply ecs_and_guard; intro Hsmall.
  apply and_iff_compat_l. exact (Hlocal child b Hless Hsmall).
Qed.

Theorem ecs_truth_row_local rho tcap tD ts tv tt tu tc ta cap D stride T U code assignment :
  er_term_denote M rho tcap cap -> er_term_denote M rho tD D -> er_term_denote M rho ts stride ->
  er_term_denote M rho tt T -> er_term_denote M rho tu U ->
  er_term_denote M rho tc code -> er_term_denote M rho ta assignment ->
  ~ er_order M stride assignment ->
  (forall child a, ~ er_order M code child -> ~ er_order M stride a ->
    (ecs_truth M T stride child a <-> ecs_truth M U stride child a)) ->
  (er_formula_denote M rho (ecs_truth_row_formula tcap tD ts tv tt tc ta) <->
   er_formula_denote M rho (ecs_truth_row_formula tcap tD ts tv tu tc ta)).
Proof.
  intros Hcap HD Hs HT HU Hc Ha Hsmall Hlocal. unfold ecs_truth_row_formula.
  rewrite !(er_or_denote M classic).
  rewrite (ecs_imp_truth_local rho tcap ts tt tu tc ta cap stride T U code assignment
    Hcap Hs HT HU Hc Ha Hsmall Hlocal),
    (ecs_not_truth_local rho tcap ts tt tu tc ta cap stride T U code assignment
    Hcap Hs HT HU Hc Ha Hsmall Hlocal),
    (ecs_all_truth_local rho tcap tD ts tt tu tc ta cap D stride T U code assignment
    Hcap HD Hs HT HU Hc Ha Hlocal). reflexivity.
Qed.

End Locality.

Print Assumptions ecs_imp_truth_local.
Print Assumptions ecs_not_truth_local.
Print Assumptions ecs_all_truth_local.
Print Assumptions ecs_truth_row_local.
