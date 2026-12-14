(** Bounded least witnesses for actual EA formulas.  The search is proved
    by the original bounded induction schema in an arbitrary EA model. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeModelLaws
  EANativeOrder EANativeInduction EANativeCodingSyntax EANativeEvalTactics
  EAAckermannBits EAAckermannComprehensionSyntax EAAckermannComprehensionAlgebra.
Unset Implicit Arguments.

Definition eah_minimum_body p := And (eaa_instance p 2 (Var 0))
  (bounded_forall (Var 1)
    (Imp (eaa_instance p 3 (Var 0)) (le (Var 1) (Var 0)))).
Definition eah_search_formula p := Or
  (bounded_forall (Var 0) (Not (eaa_instance p 2 (Var 0))))
  (bounded_exists (Var 0) (eah_minimum_body p)).

Lemma eah_search_formula_delta0 p : delta0b TEA p = true ->
  delta0b TEA (eah_search_formula p) = true.
Proof.
  intro Hp. pose proof (eaa_instance_delta0 p 2 (Var 0) Hp eq_refl) as H2.
  pose proof (eaa_instance_delta0 p 3 (Var 0) Hp eq_refl) as H3.
  apply delta0b_correct in H2 as [W2 B2]. apply delta0b_correct in H3 as [W3 B3].
  apply delta0b_correct. split.
  - unfold eah_search_formula, eah_minimum_body.
    cbn [formula_wf Or And bounded_forall bounded_exists]. now rewrite W2, W3.
  - unfold eah_search_formula, eah_minimum_body. repeat first
      [exact B2 | exact B3 | apply bounded_forall_bounded | apply bounded_exists_bounded
      | apply B_Imp | apply B_Not | apply B_Rel2].
Qed.

Definition eah_minimum M p rho n m :=
  er_formula_denote M (er_extend M m rho) p /\
  forall i, er_order M i n -> er_formula_denote M (er_extend M i rho) p -> er_order M m i.
Definition eah_search_state M p rho n :=
  (forall i, er_order M i n -> ~ er_formula_denote M (er_extend M i rho) p) \/
  exists m, er_order M m n /\ eah_minimum M p rho n m.

Section BoundedSearch.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Lemma eah_minimum_body_denote p rho n m :
  er_formula_denote M (er_extend M m (er_extend M n rho)) (eah_minimum_body p) <->
  eah_minimum M p rho n m.
Proof.
  unfold eah_minimum_body. rewrite (er_and_denote M classic).
  rewrite (eaa_instance_denote M A (er_extend M m (er_extend M n rho)) rho p 2 (Var 0) m
    ltac:(enc_eval A) ltac:(intro j; apply er_eq_refl, A)).
  rewrite (enc_bounded_forall_denote M A (er_extend M m (er_extend M n rho))
    (Var 1) _ n ltac:(enc_eval A)).
  assert (E : forall i, er_formula_denote M (er_extend M i (er_extend M m (er_extend M n rho)))
    (Imp (eaa_instance p 3 (Var 0)) (le (Var 1) (Var 0))) <->
    (er_formula_denote M (er_extend M i rho) p -> er_order M m i)).
  { intro i. cbn [er_formula_denote].
    rewrite (eaa_instance_denote M A (er_extend M i (er_extend M m (er_extend M n rho)))
      rho p 3 (Var 0) i ltac:(enc_eval A) ltac:(intro j; apply er_eq_refl, A)).
    rewrite (ean_le_variables M A). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Lemma eah_search_formula_denote p rho n :
  er_formula_denote M (er_extend M n rho) (eah_search_formula p) <->
  eah_search_state M p rho n.
Proof.
  unfold eah_search_formula. rewrite (er_or_denote M classic).
  rewrite (enc_bounded_forall_denote M A (er_extend M n rho) (Var 0) _ n ltac:(enc_eval A)),
    (enc_bounded_exists_denote M classic A (er_extend M n rho) (Var 0) _ n ltac:(enc_eval A)).
  setoid_rewrite eah_minimum_body_denote.
  assert (E : forall i, er_formula_denote M (er_extend M i (er_extend M n rho))
    (Not (eaa_instance p 2 (Var 0))) <-> ~er_formula_denote M (er_extend M i rho) p).
  { intro i. cbn [er_formula_denote].
    rewrite (eaa_instance_denote M A (er_extend M i (er_extend M n rho)) rho p 2 (Var 0) i
      ltac:(enc_eval A) ltac:(intro j; apply er_eq_refl, A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eah_bounded_search p rho n : delta0b TEA p = true -> eah_search_state M p rho n.
Proof.
  intro Hp. apply (ean_definable_induction M classic HM (eah_search_state M p rho)).
  - exists (eah_search_formula p), rho. split; [now apply eah_search_formula_delta0|].
    apply eah_search_formula_denote.
  - intros z Hz. destruct (eaa_classical_cases classic
      (er_formula_denote M (er_extend M z rho) p)) as [H|H].
    + right. exists z. split; [apply ean_order_reflexive; assumption|].
      split; [exact H|]. intros i _ _. exact (ean_zero_le M classic HM z i Hz).
    + left. intros i Hi Pi. apply H.
      exact (proj1 (eaa_predicate_value_proper M HM p rho i z
        (proj1 (erb_order_zero M B i z Hz) Hi)) Pi).
  - intros x sx Hsx [Hnone|[m [Hmx [Hm Hmin]]]].
    + destruct (eaa_classical_cases classic (er_formula_denote M (er_extend M sx rho) p))
        as [H|H].
      * right. exists sx. split; [apply ean_order_reflexive; assumption|].
        split; [exact H|]. intros i Hi Pi.
        destruct (proj1 (erb_order_successor M B i x sx Hsx) Hi) as [Hix|Ei].
        -- exfalso. exact (Hnone i Hix Pi).
        -- apply (proj1 (er_order_proper M A sx sx sx i (er_eq_refl M A sx)
             (er_eq_sym M A i sx Ei))), (ean_order_reflexive M classic HM sx).
      * left. intros i Hi Pi.
        destruct (proj1 (erb_order_successor M B i x sx Hsx) Hi) as [Hix|Ei].
        -- exact (Hnone i Hix Pi).
        -- apply H. exact (proj1 (eaa_predicate_value_proper M HM p rho i sx Ei) Pi).
    + right. exists m. assert (Hmsx : er_order M m sx).
      { exact (ean_order_transitive M classic HM m x sx Hmx
          (ean_successor_le M classic HM x sx Hsx)). }
      split; [exact Hmsx|]. split; [exact Hm|]. intros i Hi Pi.
      destruct (proj1 (erb_order_successor M B i x sx Hsx) Hi) as [Hix|Ei].
      * exact (Hmin i Hix Pi).
      * exact (proj2 (er_order_proper M A m m i sx (er_eq_refl M A m) Ei) Hmsx).
Qed.

Theorem eah_bounded_minimum p rho n : delta0b TEA p = true ->
  er_formula_denote M (er_extend M n rho) p ->
  exists m, er_order M m n /\ eah_minimum M p rho n m.
Proof.
  intros Hp Hn. destruct (eah_bounded_search p rho n Hp) as [Hnone|H]; [|exact H].
  exfalso. exact (Hnone n (ean_order_reflexive M classic HM n) Hn).
Qed.

Theorem eah_bounded_minimum_witness p rho n a : delta0b TEA p = true ->
  er_order M a n -> er_formula_denote M (er_extend M a rho) p ->
  exists m, er_order M m n /\ eah_minimum M p rho n m.
Proof.
  intros Hp Ha HP. destruct (eah_bounded_search p rho n Hp) as [Hnone|H]; [|exact H].
  exfalso. exact (Hnone a Ha HP).
Qed.

End BoundedSearch.

Print Assumptions eah_search_formula_delta0.
Print Assumptions eah_bounded_minimum_witness.
