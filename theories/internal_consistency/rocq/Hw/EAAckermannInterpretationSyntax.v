(** A literal bounded EA interpretation of H syntax.  Every auxiliary term
    value and every object quantifier ranges below the supplied universe D.
    No closure of a cut under arithmetic operations is assumed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAAckermannSyntax EAAckermannVBarSyntax.
Unset Implicit Arguments.

Definition eai_false := Not (Eq zero zero).
Definition eai_lift (sigma : nat -> term) := fun i => ren_term S (sigma i).
Definition eai_exists D p :=
  bounded_exists D (And (Not (le (ren_term S D) (Var 0))) p).
Definition eai_forall D p :=
  bounded_forall D (Imp (Not (le (ren_term S D) (Var 0))) p).

Fixpoint eai_term_graph c w n B D sigma t out :=
  match t with
  | Var i => Eq (sigma i) out
  | Fn1 0 a => eai_exists D
      (And (eai_term_graph (ren_term S c) (ren_term S w) (ren_term S n)
        (ren_term S B) (ren_term S D) (eai_lift sigma) a (Var 0))
        (eav_formula (ren_term S c) (ren_term S w) (ren_term S n)
          (ren_term S B) (Var 0) (ren_term S out)))
  | _ => eai_false
  end.

Definition eai_atom (ordered : bool) c w n B D sigma a b := eai_exists D
  (eai_exists (ren_term S D)
    (And (eai_term_graph (ren_term S (ren_term S c)) (ren_term S (ren_term S w))
        (ren_term S (ren_term S n)) (ren_term S (ren_term S B)) (ren_term S (ren_term S D))
        (eai_lift (eai_lift sigma)) a (Var 1))
      (And (eai_term_graph (ren_term S (ren_term S c)) (ren_term S (ren_term S w))
        (ren_term S (ren_term S n)) (ren_term S (ren_term S B)) (ren_term S (ren_term S D))
        (eai_lift (eai_lift sigma)) b (Var 0))
        (if ordered then eaa_member_formula (Var 1) (Var 0) else Eq (Var 1) (Var 0))))).

Fixpoint eai_formula c w n B D sigma p :=
  match p with
  | Eq a b => eai_atom false c w n B D sigma a b
  | Rel2 0 a b => eai_atom true c w n B D sigma a b
  | Imp p q => Imp (eai_formula c w n B D sigma p) (eai_formula c w n B D sigma q)
  | Not p => Not (eai_formula c w n B D sigma p)
  | All p => eai_forall D
      (eai_formula (ren_term S c) (ren_term S w) (ren_term S n)
        (ren_term S B) (ren_term S D) (up_subst sigma) p)
  | _ => eai_false
  end.

Lemma eai_and_delta0 p q : delta0b TEA p = true -> delta0b TEA q = true ->
  delta0b TEA (And p q) = true.
Proof.
  intros Hp Hq. apply delta0b_correct in Hp as [Wp Bp].
  apply delta0b_correct in Hq as [Wq Bq]. apply delta0b_correct. split.
  - cbn [And formula_wf]. now rewrite Wp, Wq.
  - now apply arithmetic_bounded_and.
Qed.

Lemma eai_exists_delta0 D p : term_wf TEA D = true -> delta0b TEA p = true ->
  delta0b TEA (eai_exists D p) = true.
Proof.
  intros HD Hp. apply delta0b_correct in Hp as [Wp Bp].
  apply delta0b_correct. split.
  - apply bounded_exists_language; [exact HD|].
    cbn [formula_wf And le]. now rewrite term_wf_ren, HD, Wp.
  - apply bounded_exists_bounded, arithmetic_bounded_and; [apply B_Not, B_Rel2|exact Bp].
Qed.

Lemma eai_forall_delta0 D p : term_wf TEA D = true -> delta0b TEA p = true ->
  delta0b TEA (eai_forall D p) = true.
Proof.
  intros HD Hp. apply delta0b_correct in Hp as [Wp Bp].
  apply delta0b_correct. split.
  - unfold eai_forall, bounded_forall. cbn [formula_wf le].
    now rewrite term_wf_ren, HD, Wp.
  - apply bounded_forall_bounded, B_Imp; [apply B_Not, B_Rel2|exact Bp].
Qed.

Theorem eai_term_graph_delta0 t c w n B D sigma out :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA B = true -> term_wf TEA D = true ->
  (forall i, term_wf TEA (sigma i) = true) -> term_wf TEA out = true ->
  delta0b TEA (eai_term_graph c w n B D sigma t out) = true.
Proof.
  revert c w n B D sigma out. induction t; intros c w j B D sigma out Hc Hw Hj HB HD Hs Ho;
    cbn [eai_term_graph]; try reflexivity.
  - unfold delta0b. cbn [formula_wf boundedb]. now rewrite Hs, Ho.
  - destruct n; [|reflexivity]. apply eai_exists_delta0; [exact HD|].
    apply eai_and_delta0.
    + apply IHt; rewrite ?term_wf_ren; try assumption; try reflexivity.
      intro i. unfold eai_lift. now rewrite term_wf_ren.
    + apply eav_formula_delta0; rewrite ?term_wf_ren; assumption || reflexivity.
Qed.

Lemma eai_atom_delta0 ordered c w n B D sigma a b :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA B = true -> term_wf TEA D = true ->
  (forall i, term_wf TEA (sigma i) = true) ->
  delta0b TEA (eai_atom ordered c w n B D sigma a b) = true.
Proof.
  intros Hc Hw Hn HB HD Hs. apply eai_exists_delta0; [exact HD|].
  apply eai_exists_delta0; [now rewrite term_wf_ren|].
  apply eai_and_delta0.
  - apply eai_term_graph_delta0; rewrite ?term_wf_ren; try assumption; try reflexivity.
    intro i. unfold eai_lift. now rewrite !term_wf_ren.
  - apply eai_and_delta0.
    + apply eai_term_graph_delta0; rewrite ?term_wf_ren; try assumption; try reflexivity.
      intro i. unfold eai_lift. now rewrite !term_wf_ren.
    + destruct ordered; [apply eaa_member_delta0|]; reflexivity.
Qed.

Theorem eai_formula_delta0 p c w n B D sigma :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA B = true -> term_wf TEA D = true ->
  (forall i, term_wf TEA (sigma i) = true) ->
  delta0b TEA (eai_formula c w n B D sigma p) = true.
Proof.
  revert c w n B D sigma. induction p; intros c w j B D sigma Hc Hw Hj HB HD Hs;
    cbn [eai_formula]; try reflexivity.
  - now apply eai_atom_delta0.
  - destruct n; [now apply eai_atom_delta0|reflexivity].
  - specialize (IHp1 c w j B D sigma Hc Hw Hj HB HD Hs).
    specialize (IHp2 c w j B D sigma Hc Hw Hj HB HD Hs).
    apply delta0b_correct in IHp1 as [Wp Bp]. apply delta0b_correct in IHp2 as [Wq Bq].
    apply delta0b_correct. split; [cbn; now rewrite Wp, Wq|now apply B_Imp].
  - specialize (IHp c w j B D sigma Hc Hw Hj HB HD Hs).
    apply delta0b_correct in IHp as [Wp Bp]. apply delta0b_correct.
    split; [exact Wp|now apply B_Not].
  - apply eai_forall_delta0; [exact HD|]. apply IHp; rewrite ?term_wf_ren; try assumption.
    intros [|i]; cbn [up_subst]; [reflexivity|now rewrite term_wf_ren].
Qed.

Lemma eai_exists_scoped k D p : scoped_term k D = true -> scoped (S k) p = true ->
  scoped k (eai_exists D p) = true.
Proof.
  intros HD Hp. apply bounded_exists_scoped; [exact HD|].
  cbn [scoped And le]. now rewrite arithmetic_scoped_lift, HD, Hp.
Qed.

Lemma eai_forall_scoped k D p : scoped_term k D = true -> scoped (S k) p = true ->
  scoped k (eai_forall D p) = true.
Proof.
  intros HD Hp. apply bounded_forall_scoped; [exact HD|].
  cbn [scoped le]. now rewrite arithmetic_scoped_lift, HD, Hp.
Qed.

Theorem eai_term_graph_scoped t k m c w n B D sigma out :
  scoped_term k t = true -> scoped_term m c = true -> scoped_term m w = true ->
  scoped_term m n = true -> scoped_term m B = true -> scoped_term m D = true ->
  (forall i, i < k -> scoped_term m (sigma i) = true) -> scoped_term m out = true ->
  scoped m (eai_term_graph c w n B D sigma t out) = true.
Proof.
  revert k m c w n B D sigma out. induction t;
    intros k m c w j B D sigma out Ht Hc Hw Hj HB HD Hs Ho;
    cbn [eai_term_graph]; try reflexivity.
  - cbn [scoped_term] in Ht. apply Nat.ltb_lt in Ht.
    cbn [scoped]. now rewrite (Hs n Ht), Ho.
  - destruct n; [|reflexivity]. cbn [scoped_term] in Ht.
    apply eai_exists_scoped; [exact HD|]. cbn [And scoped].
    assert (HG : scoped (S m) (eai_term_graph (ren_term S c) (ren_term S w)
      (ren_term S j) (ren_term S B) (ren_term S D) (eai_lift sigma) t (Var 0)) = true).
    { eapply IHt; rewrite ?arithmetic_scoped_lift; try eassumption; try reflexivity.
      intros i Hi. unfold eai_lift. rewrite arithmetic_scoped_lift. now apply Hs. }
    rewrite HG. cbn [andb]. apply eav_formula_scoped;
      rewrite ?arithmetic_scoped_lift; assumption || reflexivity.
Qed.

Lemma eai_atom_scoped ordered k m c w n B D sigma a b :
  scoped_term k a = true -> scoped_term k b = true ->
  scoped_term m c = true -> scoped_term m w = true -> scoped_term m n = true ->
  scoped_term m B = true -> scoped_term m D = true ->
  (forall i, i < k -> scoped_term m (sigma i) = true) ->
  scoped m (eai_atom ordered c w n B D sigma a b) = true.
Proof.
  intros Ha Hb Hc Hw Hn HB HD Hs. apply eai_exists_scoped; [exact HD|].
  apply eai_exists_scoped; [now rewrite arithmetic_scoped_lift|]. cbn [And scoped].
  assert (Hs2 : forall i, i < k -> scoped_term (S (S m)) (eai_lift (eai_lift sigma) i) = true).
  { intros i Hi. unfold eai_lift. rewrite !arithmetic_scoped_lift. now apply Hs. }
  apply andb_true_iff. split.
  - eapply eai_term_graph_scoped with (k := k); rewrite ?arithmetic_scoped_lift;
      eassumption || reflexivity.
  - apply andb_true_iff. split.
    + eapply eai_term_graph_scoped with (k := k); rewrite ?arithmetic_scoped_lift;
        eassumption || reflexivity.
    + destruct ordered; [apply eaa_member_scoped|]; reflexivity.
Qed.

Theorem eai_formula_scoped p k m c w n B D sigma :
  scoped k p = true -> scoped_term m c = true -> scoped_term m w = true ->
  scoped_term m n = true -> scoped_term m B = true -> scoped_term m D = true ->
  (forall i, i < k -> scoped_term m (sigma i) = true) ->
  scoped m (eai_formula c w n B D sigma p) = true.
Proof.
  revert k m c w n B D sigma. induction p;
    intros k m c w j B D sigma Hp Hc Hw Hj HB HD Hs;
    cbn [eai_formula]; try reflexivity.
  - cbn [scoped] in Hp. apply andb_true_iff in Hp as [Ha Hb].
    exact (eai_atom_scoped false k m c w j B D sigma t t0 Ha Hb Hc Hw Hj HB HD Hs).
  - destruct n; [|reflexivity]. cbn [scoped] in Hp. apply andb_true_iff in Hp as [Ha Hb].
    exact (eai_atom_scoped true k m c w j B D sigma t t0 Ha Hb Hc Hw Hj HB HD Hs).
  - cbn [scoped] in *. apply andb_true_iff in Hp as [Hp Hq].
    rewrite (IHp1 k m c w j B D sigma Hp Hc Hw Hj HB HD Hs),
      (IHp2 k m c w j B D sigma Hq Hc Hw Hj HB HD Hs). reflexivity.
  - exact (IHp k m c w j B D sigma Hp Hc Hw Hj HB HD Hs).
  - apply eai_forall_scoped; [exact HD|]. eapply IHp;
      rewrite ?arithmetic_scoped_lift; try eassumption.
    intros [|i] Hi; cbn [up_subst]; [reflexivity|].
    rewrite arithmetic_scoped_lift. apply Hs. lia.
Qed.

Print Assumptions eai_term_graph_delta0.
Print Assumptions eai_formula_delta0.
Print Assumptions eai_term_graph_scoped.
Print Assumptions eai_formula_scoped.
