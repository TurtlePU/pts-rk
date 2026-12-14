(** Uniform bounds for all evaluations of a term over bounded inputs. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder SumRelationalSemantics EAPredicateBoundedTermSemantics
  EAPredicateBoundedGrowth.
Unset Implicit Arguments.

Fixpoint epb_term_height t :=
  match t with
  | Var _ | Fn0 _ => 0
  | Fn1 _ a => S (epb_term_height a)
  | Fn2 _ a b => S (Nat.max (epb_term_height a) (epb_term_height b))
  end.

Lemma epb_scoped_occurrence t n i : scoped_term n t = true ->
  occurs_term i t = true -> i < n.
Proof.
  intros Hs Ho. destruct (Nat.lt_ge_cases i n); [assumption|].
  rewrite (scoped_term_no_occurs n i t H Hs) in Ho. discriminate.
Qed.

Section Uniform.
Context (M : ea_rel_structure) (classic : sum_classical) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma epb_iter_prefix n m tau t b c : n <= m ->
  er_term_denote M tau (epb_iter n t) b ->
  er_term_denote M tau (epb_iter m t) c -> er_order M b c.
Proof.
  intros Hnm Hb Hc. replace m with ((m-n)+n) in Hc by lia.
  rewrite epb_iter_add in Hc.
  exact (epb_iter_lower M classic HM (m-n) tau (epb_iter n t) b c Hb Hc).
Qed.

Lemma epb_variable_ready rho i b c v : er_order M (rho i) b -> er_order M b c ->
  er_term_denote M rho (Var i) v -> epb_term_eval M rho (Var i) c v.
Proof.
  intros Hi Hbc Hv. split; [|exact Hv].
  apply (proj1 (er_order_proper M A (rho i) v c c Hv (er_eq_refl M A c))).
  exact (ean_order_transitive M classic HM (rho i) b c Hi Hbc).
Qed.

Theorem epb_uniform_term n : forall t rho tau seed b c v,
  epb_term_height t <= n ->
  (forall i, occurs_term i t = true -> er_order M (rho i) b) ->
  er_term_denote M tau seed b -> er_term_denote M tau (epb_iter n seed) c ->
  er_term_denote M rho t v -> epb_term_eval M rho t c v.
Proof.
  induction n as [|n IH]; intros t rho tau seed b c v Hheight Hvals Hb HC Hv.
  - destruct t; cbn [epb_term_height] in Hheight; try lia.
    + apply (epb_variable_ready rho n b c v); [apply Hvals, Nat.eqb_refl| |exact Hv].
      exact (epb_iter_lower M classic HM 0 tau seed b c Hb HC).
    + split; [exact (ean_zero_le M classic HM v c Hv)|exact Hv].
  - destruct t; cbn [epb_term_height] in Hheight.
    + apply (epb_variable_ready rho n0 b c v); [apply Hvals, Nat.eqb_refl| |exact Hv].
      exact (epb_iter_lower M classic HM (S n) tau seed b c Hb HC).
    + split; [exact (ean_zero_le M classic HM v c Hv)|exact Hv].
    + apply epb_grow_eval in HC as [d [HD HG]]. destruct Hv as [x [Hx Hf]].
      assert (HX : epb_term_eval M rho t d x).
      { exact (IH t rho tau seed b d x ltac:(lia) Hvals Hb HD Hx). }
      split.
      * exact (epb_growth_unary M classic HM n0 x v d c
          (epb_term_eval_bound M rho t d x HX) Hf HG).
      * exists x. split; [|exact Hf].
        exact (epb_term_eval_monotone M classic HM t rho d c x
          (epb_growth_lower M classic HM d c HG) HX).
    + apply epb_grow_eval in HC as [d [HD HG]]. destruct Hv as [x [y [Hx [Hy Hf]]]].
      assert (HX : epb_term_eval M rho t1 d x).
      { apply (IH t1 rho tau seed b d x); try assumption.
        - pose proof (Nat.le_max_l (epb_term_height t1) (epb_term_height t2)). lia.
        - intros i Hi. apply Hvals. cbn [occurs_term]. apply orb_true_iff; auto. }
      assert (HY : epb_term_eval M rho t2 d y).
      { apply (IH t2 rho tau seed b d y); try assumption.
        - pose proof (Nat.le_max_r (epb_term_height t1) (epb_term_height t2)). lia.
        - intros i Hi. apply Hvals. cbn [occurs_term]. apply orb_true_iff; auto. }
      split.
      * exact (epb_growth_binary M classic HM n0 x y v d c
          (epb_term_eval_bound M rho t1 d x HX) (epb_term_eval_bound M rho t2 d y HY) Hf HG).
      * exists x,y. split; [|split; [|exact Hf]].
        -- exact (epb_term_eval_monotone M classic HM t1 rho d c x
            (epb_growth_lower M classic HM d c HG) HX).
        -- exact (epb_term_eval_monotone M classic HM t2 rho d c y
            (epb_growth_lower M classic HM d c HG) HY).
Qed.

End Uniform.

Print Assumptions epb_iter_prefix.
Print Assumptions epb_uniform_term.
