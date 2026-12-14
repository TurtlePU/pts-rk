(** Explicit predicate instantiation and the bounded induction formula used
    for Ackermann subset comprehension. The original predicate has its
    tested element in slot zero and arbitrary parameters in later slots. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAHilbertSubstitution EARelationalSemantics EAAckermannSyntax.
Unset Implicit Arguments.

Definition eaa_instance (p : formula) (shift : nat) (t : term) :=
  subst (fun j => match j with 0 => t | S k => Var (shift + k) end) p.

Theorem eaa_instance_delta0 p shift t : delta0b TEA p = true ->
  term_wf TEA t = true -> delta0b TEA (eaa_instance p shift t) = true.
Proof.
  intros Hp Ht. apply ea_delta0_substitution; [intros [|j]; cbn; assumption || reflexivity|exact Hp].
Qed.

Theorem eaa_instance_scoped p shift k t : scoped (S k) p = true ->
  scoped_term (shift + k) t = true -> scoped (shift + k) (eaa_instance p shift t) = true.
Proof.
  intros Hp Ht. apply scoped_subst with (n := S k); [|exact Hp].
  intros [|j] Hj; [exact Ht|]. cbn. apply Nat.ltb_lt. lia.
Qed.

Theorem eaa_instance_denote M (A : er_algebra M) rho tau p shift t x :
  er_term_denote M rho t x ->
  (forall j, er_equality M (rho (shift + j)) (tau j)) ->
  (er_formula_denote M rho (eaa_instance p shift t) <->
    er_formula_denote M (er_extend M x tau) p).
Proof.
  intros Hx E. apply (er_formula_denote_subst M A).
  intros [|j]; cbn [er_extend]; [exact Hx|]. exact (E j).
Qed.

(** Environment: n, fixed bound, predicate parameters. The successive
    binders introduce offset, old code, new code, and inspected bit index. *)
Definition eaa_filter_matrix p :=
  Iff (eaa_member_formula (Var 0) (Var 1))
    (And (eaa_member_formula (Var 0) (Var 2))
      (eaa_instance p 6 (add (Var 3) (Var 0)))).
Definition eaa_filter_prefix_formula p := bounded_forall (Var 3) (eaa_filter_matrix p).
Definition eaa_filter_witness_formula p := bounded_exists (Var 0) (eaa_filter_prefix_formula p).
Definition eaa_filter_body p :=
  Imp (le (add (Var 1) (Var 2)) (Var 3)) (eaa_filter_witness_formula p).
Definition eaa_comprehension_predicate p :=
  bounded_forall (Var 1) (bounded_forall (Var 2) (eaa_filter_body p)).

Theorem eaa_comprehension_predicate_delta0 p : delta0b TEA p = true ->
  delta0b TEA (eaa_comprehension_predicate p) = true.
Proof.
  intro Hp. pose proof (eaa_instance_delta0 p 6 (add (Var 3) (Var 0)) Hp eq_refl) as Hi.
  apply delta0b_correct in Hi as [Hw Hb]. apply delta0b_correct. split.
  - change ((formula_wf TEA (eaa_instance p 6 (add (Var 3) (Var 0))) &&
      (formula_wf TEA (eaa_instance p 6 (add (Var 3) (Var 0))) && true)) = true).
    now rewrite Hw.
  - unfold eaa_comprehension_predicate, eaa_filter_body, eaa_filter_witness_formula,
      eaa_filter_prefix_formula, eaa_filter_matrix. repeat first
      [ exact Hb | apply bounded_forall_bounded | apply bounded_exists_bounded
      | apply bit_formula_bounded | apply B_Imp | apply B_Not | apply B_Rel2 | apply B_Eq ].
Qed.

Print Assumptions eaa_instance_delta0.
Print Assumptions eaa_instance_scoped.
Print Assumptions eaa_comprehension_predicate_delta0.
