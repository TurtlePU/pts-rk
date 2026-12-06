(** Shared denotation steps for packed assignment relations. Every bound,
    valuation, and term witness remains explicit; the original EA model
    supplies the order law needed to remove a redundant weak bound. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeCodingSyntax EANativeEvalTactics EANativeOrder
  EANativePredecessor EANativeFieldSemantics.
From Hw Require Export EANativeDenoteTactics.
Unset Implicit Arguments.

Lemma enad_guarded2 {X Y : Type} (P : X -> Prop) (Q : Y -> Prop) (R : X -> Y -> Prop) :
  (forall x, P x -> forall y, Q y -> R x y) <-> forall x y, P x -> Q y -> R x y.
Proof. firstorder. Qed.
Lemma enad_guarded3 {X Y Z : Type} (P : X -> Prop) (Q : Y -> Prop) (R : Z -> Prop)
    (T : X -> Y -> Z -> Prop) :
  (forall x, P x -> forall y, Q y -> forall z, R z -> T x y z) <->
  forall x y z, P x -> Q y -> R z -> T x y z.
Proof. firstorder. Qed.
Lemma enad_and_imp (P Q R : Prop) : ((P /\ Q) -> R) <-> (P -> Q -> R).
Proof. tauto. Qed.

Section StrictBounds.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma enad_strict_forall rho t p b (P : er_carrier M -> Prop) :
  er_term_denote M rho t b ->
  (forall x, er_formula_denote M (er_extend M x rho) p <-> P x) ->
  (er_formula_denote M rho (bounded_forall t (Imp (Not (le (ren_term S t) (Var 0))) p)) <->
    forall x, ~ er_order M b x -> P x).
Proof.
  intros Hb Hp. rewrite (enc_bounded_forall_denote M A rho t _ b Hb).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
    (le (ren_term S t) (Var 0)) <-> er_order M b x).
  { intro x. apply (er_le_values M A _ _ _ b x); enc_eval A. }
  setoid_rewrite enc_imp_denote. setoid_rewrite enc_not_denote.
  setoid_rewrite E. setoid_rewrite Hp. split.
  - intros H x Hx. apply H; [destruct (ean_order_total M classic HM x b); tauto|exact Hx].
  - intros H x _ Hx. exact (H x Hx).
Qed.

Lemma enad_strict_exists rho t p b (P : er_carrier M -> Prop) :
  er_term_denote M rho t b ->
  (forall x, er_formula_denote M (er_extend M x rho) p <-> P x) ->
  (er_formula_denote M rho (bounded_exists t (And (Not (le (ren_term S t) (Var 0))) p)) <->
    exists x, ~ er_order M b x /\ P x).
Proof.
  intros Hb Hp. rewrite (enc_bounded_exists_denote M classic A rho t _ b Hb).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
    (le (ren_term S t) (Var 0)) <-> er_order M b x).
  { intro x. apply (er_le_values M A _ _ _ b x); enc_eval A. }
  setoid_rewrite (er_and_denote M classic). setoid_rewrite enc_not_denote.
  setoid_rewrite E. setoid_rewrite Hp. split.
  - intros [x [_ Hx]]. now exists x.
  - intros [x [Hx HP]]. exists x. split; [destruct (ean_order_total M classic HM x b); tauto|auto].
Qed.
End StrictBounds.

(** This callback recognizes only the displayed atomic relation. It obtains
    actual term witnesses from the caller's syntax-directed evaluator. *)
Ltac enad_atom M classic A term_tac :=
  first [ eapply (ean_field_denote M classic A); term_tac
        | eapply (er_le_values M A); term_tac
        | apply (ean_successor_variables M A)
        | lazymatch goal with
          | |- er_formula_denote _ ?rho (Eq ?tz (add ?tx ?ty)) <-> er_addition _ ?x ?y ?z =>
              rewrite (enc_eq_value M A rho tz (add tx ty) z ltac:(term_tac));
              apply (erv_binary M A rho 0 tx ty x y z); term_tac
          end ].

Print Assumptions enad_strict_forall.
Print Assumptions enad_strict_exists.
