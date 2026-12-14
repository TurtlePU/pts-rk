(** Transitive, V-closed induced structures and bounded absoluteness.
    These results concern the actual first-order syntax. They use neither
    excluded middle nor an arbitrary-predicate Separation principle. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories HSetoidSemantics.
Unset Implicit Arguments.

Record hs_substructure (M : h_setoid_structure) : Type := {
  hsu_domain : hs_carrier M -> Prop;
  hsu_default : hs_carrier M;
  hsu_default_in : hsu_domain hsu_default;
  hsu_transitive : forall x y, hsu_domain y -> hs_membership M x y -> hsu_domain x;
  hsu_vclosed : forall x, hsu_domain x -> hsu_domain (hs_hierarchy M x)
}.
Arguments hsu_domain {M} _ _.
Arguments hsu_default {M} _.
Arguments hsu_default_in {M} _.
Arguments hsu_transitive {M} _ _ _ _ _.
Arguments hsu_vclosed {M} _ _ _.

Definition hs_restrict M (U : hs_substructure M) : h_setoid_structure :=
  {| hs_carrier := {x : hs_carrier M | hsu_domain U x};
     hs_equality := fun x y => hs_equality M (proj1_sig x) (proj1_sig y);
     hs_membership := fun x y => hs_membership M (proj1_sig x) (proj1_sig y);
     hs_hierarchy := fun x => exist _ (hs_hierarchy M (proj1_sig x))
       (hsu_vclosed U (proj1_sig x) (proj2_sig x));
     hs_default := exist _ (hsu_default U) (hsu_default_in U) |}.

Definition hs_restrict_valuation M (U : hs_substructure M)
    (rho : hs_valuation (hs_restrict M U)) : hs_valuation M :=
  fun n => proj1_sig (rho n).

Theorem hs_restrict_term M U rho tau t :
  (forall n, proj1_sig (rho n) = tau n) -> term_wf TH t = true ->
  proj1_sig (hs_term_denote (hs_restrict M U) rho t) = hs_term_denote M tau t.
Proof.
  intros E Hw. induction t; cbn in Hw |- *; try discriminate.
  - apply E.
  - destruct n; cbn in Hw |- *; try discriminate. now rewrite IHt.
Qed.

Theorem hs_term_denote_fresh M x rho tau t :
  occurs_term x t = false -> (forall n, n <> x -> rho n = tau n) ->
  hs_term_denote M rho t = hs_term_denote M tau t.
Proof.
  intros Hfresh E. induction t; cbn in *; try reflexivity.
  - apply E. now apply Nat.eqb_neq in Hfresh.
  - destruct n; cbn; [now rewrite IHt|reflexivity].
Qed.

Theorem hs_bounded_absolute_general M U p : bounded p -> formula_wf TH p = true ->
  forall rho tau, (forall n, proj1_sig (rho n) = tau n) ->
    (hs_formula_denote (hs_restrict M U) rho p <-> hs_formula_denote M tau p).
Proof.
  intro Hb. induction Hb as [a b|r a|r a b|r a b c|p Hp IHp|p q Hp IHp Hq IHq|
    t p Hfresh Hp IHp]; intros Hw rho tau E; cbn in Hw |- *; try discriminate.
  - apply andb_true_iff in Hw as [Ha Hb].
    now rewrite (hs_restrict_term M U rho tau a E Ha), (hs_restrict_term M U rho tau b E Hb).
  - destruct r; cbn in Hw |- *; try discriminate. apply andb_true_iff in Hw as [Ha Hb].
    now rewrite (hs_restrict_term M U rho tau a E Ha), (hs_restrict_term M U rho tau b E Hb).
  - now rewrite (IHp Hw rho tau E).
  - apply andb_true_iff in Hw as [Hwp Hwq].
    now rewrite (IHp Hwp rho tau E), (IHq Hwq rho tau E).
  - apply andb_true_iff in Hw as [Ht Hwp].
    split.
    + intros Hall x Hx.
      assert (Hxbound : hsu_domain U (hs_term_denote M (hs_extend M x tau) t)).
      { rewrite (hs_term_denote_fresh M 0 (hs_extend M x tau)
          (hs_extend M (hsu_default U) tau) t Hfresh).
        - rewrite <- (hs_restrict_term M U
            (hs_extend (hs_restrict M U) (hs_default (hs_restrict M U)) rho)
            (hs_extend M (hsu_default U) tau) t).
          + apply proj2_sig.
          + intros [|n]; cbn; [reflexivity|apply E].
          + exact Ht.
        - intros [|n] Hn; [contradiction|reflexivity]. }
      assert (Hxin : hsu_domain U x) by (eapply hsu_transitive; eassumption).
      set (xx := exist (hsu_domain U) x Hxin).
      assert (Ee : forall n, proj1_sig (hs_extend (hs_restrict M U) xx rho n) =
          hs_extend M x tau n).
      { intros [|n]; cbn; [reflexivity|apply E]. }
      apply (proj1 (IHp Hwp _ _ Ee)). apply (Hall xx).
      change (hs_membership M x
        (proj1_sig (hs_term_denote (hs_restrict M U) (hs_extend (hs_restrict M U) xx rho) t))).
      now rewrite (hs_restrict_term M U _ _ t Ee Ht).
    + intros Hall x Hx.
      assert (Ee : forall n, proj1_sig (hs_extend (hs_restrict M U) x rho n) =
          hs_extend M (proj1_sig x) tau n).
      { intros [|n]; cbn; [reflexivity|apply E]. }
      apply (proj2 (IHp Hwp _ _ Ee)). apply Hall.
      change (hs_membership M (proj1_sig x)
        (proj1_sig (hs_term_denote (hs_restrict M U) (hs_extend (hs_restrict M U) x rho) t))) in Hx.
      now rewrite (hs_restrict_term M U _ _ t Ee Ht) in Hx.
Qed.

Theorem hs_bounded_absolute M U p : bounded p -> formula_wf TH p = true ->
  forall rho, hs_formula_denote (hs_restrict M U) rho p <->
    hs_formula_denote M (hs_restrict_valuation M U rho) p.
Proof. intros Hb Hw rho. eapply hs_bounded_absolute_general; eauto. Qed.

Theorem hs_delta0_absolute M U p : delta0b TH p = true ->
  forall rho, hs_formula_denote (hs_restrict M U) rho p <->
    hs_formula_denote M (hs_restrict_valuation M U rho) p.
Proof.
  unfold delta0b. intro H. apply andb_true_iff in H as [Hw Hb].
  apply hs_bounded_absolute; [now apply boundedb_sound|exact Hw].
Qed.

Print Assumptions hs_restrict_term.
Print Assumptions hs_bounded_absolute_general.
Print Assumptions hs_delta0_absolute.
