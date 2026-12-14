(** Explicit graph witnesses for functional EA terms and formulas.
    This pass preserves semantics; it does not claim that arbitrary formulas
    become prenex.  The checked bit example supplies its finite witness prefix
    explicitly, while the cut module treats bounded predicate matrices. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories RelationalInterpretation
  EARelationalSemantics SumRelationalSemantics.
Unset Implicit Arguments.

Definition epn_lift_slots (f : nat -> nat) : nat -> nat := fun i => S (f i).
Definition epn_under (f : nat -> nat) : nat -> nat :=
  fun i => match i with 0 => 0 | S j => S (f j) end.

Fixpoint epn_term_graph (t : term) (f : nat -> nat) (out : nat) : formula :=
  match t with
  | Var i => Eq (Var (f i)) (Var out)
  | Fn0 _ => Rel1 0 (Var out)
  | Fn1 op a => Ex (And (epn_term_graph a (epn_lift_slots f) 0)
      (Rel2 (match op with 0 => 1 | _ => 2 end) (Var 0) (Var (S out))))
  | Fn2 op a b => Ex (Ex
      (And (epn_term_graph a (epn_lift_slots (epn_lift_slots f)) 1)
        (And (epn_term_graph b (epn_lift_slots (epn_lift_slots f)) 0)
          (Rel3 (match op with 0 => 0 | _ => 1 end)
            (Var 1) (Var 0) (Var (S (S out)))))))
  end.

Definition epn_binary_atom (ordered : bool) a b f : formula := Ex (Ex
  (And (epn_term_graph a (epn_lift_slots (epn_lift_slots f)) 1)
    (And (epn_term_graph b (epn_lift_slots (epn_lift_slots f)) 0)
      (if ordered then le (Var 1) (Var 0) else Eq (Var 1) (Var 0))))).

Definition epn_false : formula := Not (All (Eq (Var 0) (Var 0))).
Fixpoint epn_formula (p : formula) (f : nat -> nat) : formula :=
  match p with
  | Eq a b => epn_binary_atom false a b f
  | Rel2 0 a b => epn_binary_atom true a b f
  | Rel1 _ _ | Rel2 _ _ _ | Rel3 _ _ _ _ => epn_false
  | Imp p q => Imp (epn_formula p f) (epn_formula q f)
  | Not p => Not (epn_formula p f)
  | All p => All (epn_formula p (epn_under f))
  end.

Fixpoint epn_all (n : nat) (p : formula) : formula :=
  match n with 0 => p | S k => All (epn_all k p) end.
Fixpoint epn_ex (n : nat) (p : formula) : formula :=
  match n with 0 => p | S k => Ex (epn_ex k p) end.
Definition epn_negative_sentence n p := epn_all n (Not p).

Lemma epn_ex_denote M (classic : sum_classical) D rho p :
  sum_rel_denote M D rho (Ex p) <->
  exists x, D x /\ sum_rel_denote M D (er_extend M x rho) p.
Proof.
  cbn [Ex sum_rel_denote]. split.
  - intro H. apply classic. intro Hno. apply H. intros x Hx Hp.
    apply Hno. exists x. auto.
  - intros [x [Hx Hp]] H. exact (H x Hx Hp).
Qed.

Theorem epn_term_graph_language t f out :
  formula_wf TPred (epn_term_graph t f out) = true.
Proof.
  revert f out. induction t; intros f out; cbn [epn_term_graph];
    cbn [Ex And formula_wf term_wf]; try reflexivity.
  - rewrite IHt. destruct n; reflexivity.
  - rewrite IHt1, IHt2. destruct n; reflexivity.
Qed.

Theorem epn_formula_language p f : formula_wf TPred (epn_formula p f) = true.
Proof.
  revert f. induction p; intro f; cbn [epn_formula];
    try (unfold epn_false; reflexivity).
  - unfold epn_binary_atom. cbn [Ex And formula_wf term_wf].
    rewrite !epn_term_graph_language. reflexivity.
  - destruct n; [|unfold epn_false; reflexivity].
    unfold epn_binary_atom. cbn [Ex And formula_wf term_wf le].
    rewrite !epn_term_graph_language. reflexivity.
  - cbn [formula_wf]. now rewrite IHp1, IHp2.
  - cbn [formula_wf]. apply IHp.
  - cbn [formula_wf]. apply IHp.
Qed.

Theorem epn_term_graph_scoped t n m f out :
  scoped_term n t = true -> (forall i, i < n -> f i < m) -> out < m ->
  scoped m (epn_term_graph t f out) = true.
Proof.
  revert n m f out. induction t; intros bound m f out Hs Hf Ho.
  - cbn [scoped_term] in Hs. apply Nat.ltb_lt in Hs.
    cbn [epn_term_graph scoped scoped_term]. apply andb_true_iff; split;
      apply Nat.ltb_lt; auto.
  - cbn [epn_term_graph scoped scoped_term]. apply Nat.ltb_lt; exact Ho.
  - cbn [scoped_term] in Hs.
    cbn [epn_term_graph Ex And scoped scoped_term].
    rewrite (IHt bound (S m) (epn_lift_slots f) 0 Hs).
    + cbn. apply Nat.ltb_lt; lia.
    + intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
    + lia.
  - cbn [scoped_term] in Hs. apply andb_true_iff in Hs as [Ha Hb].
    cbn [epn_term_graph Ex And scoped scoped_term].
    rewrite (IHt1 bound (S (S m)) (epn_lift_slots (epn_lift_slots f)) 1 Ha),
      (IHt2 bound (S (S m)) (epn_lift_slots (epn_lift_slots f)) 0 Hb).
    + cbn. apply Nat.ltb_lt; lia.
    + intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
    + lia.
    + intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
    + lia.
Qed.

Lemma epn_binary_atom_scoped ordered a b n m f :
  scoped_term n a = true -> scoped_term n b = true ->
  (forall i, i < n -> f i < m) -> scoped m (epn_binary_atom ordered a b f) = true.
Proof.
  intros Ha Hb Hf. unfold epn_binary_atom. cbn [Ex And scoped scoped_term].
  rewrite (epn_term_graph_scoped a n (S (S m))
    (epn_lift_slots (epn_lift_slots f)) 1 Ha),
    (epn_term_graph_scoped b n (S (S m))
    (epn_lift_slots (epn_lift_slots f)) 0 Hb).
  - destruct ordered; reflexivity.
  - intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
  - lia.
  - intros i Hi. unfold epn_lift_slots. specialize (Hf i Hi). lia.
  - lia.
Qed.

Theorem epn_formula_scoped p n m f : scoped n p = true ->
  (forall i, i < n -> f i < m) -> scoped m (epn_formula p f) = true.
Proof.
  revert n m f. induction p; intros bound m f Hs Hf; cbn [epn_formula];
    try (unfold epn_false; reflexivity).
  - cbn [scoped] in Hs. apply andb_true_iff in Hs as [Ha Hb].
    exact (epn_binary_atom_scoped false t t0 bound m f Ha Hb Hf).
  - destruct n; [|unfold epn_false; reflexivity].
    cbn [scoped] in Hs. apply andb_true_iff in Hs as [Ha Hb].
    exact (epn_binary_atom_scoped true t t0 bound m f Ha Hb Hf).
  - cbn [scoped] in *. apply andb_true_iff in Hs as [Hp Hq].
    now rewrite (IHp1 bound m f Hp Hf), (IHp2 bound m f Hq Hf).
  - cbn [scoped] in *. exact (IHp bound m f Hs Hf).
  - cbn [scoped] in *. apply (IHp (S bound) (S m) (epn_under f) Hs).
    intros [|i] Hi; cbn [epn_under]; [lia|specialize (Hf i ltac:(lia)); lia].
Qed.

Definition epn_delta0_checked p : option formula :=
  if delta0b TEA p then Some (epn_formula p (fun i => i)) else None.

Theorem epn_delta0_checked_exact p q : epn_delta0_checked p = Some q ->
  delta0b TEA p = true /\ q = epn_formula p (fun i => i).
Proof.
  unfold epn_delta0_checked. destruct (delta0b TEA p) eqn:H; [|discriminate].
  intro E. inversion E. auto.
Qed.

Theorem epn_delta0_checked_guards p q : epn_delta0_checked p = Some q ->
  formula_wf TPred q = true /\ forall n, scoped n p = true -> scoped n q = true.
Proof.
  intro H. apply epn_delta0_checked_exact in H as [_ ->].
  split; [apply epn_formula_language|]. intros n Hn.
  exact (epn_formula_scoped p n n (fun i => i) Hn ltac:(auto)).
Qed.

Theorem epn_term_graph_denote M (classic : sum_classical) t f out rho :
  sum_rel_denote M (fun _ => True) rho (epn_term_graph t f out) <->
  er_term_denote M (fun i => rho (f i)) t (rho out).
Proof.
  revert f out rho. induction t; intros f out rho; cbn [epn_term_graph].
  - reflexivity.
  - reflexivity.
  - rewrite (epn_ex_denote M classic). setoid_rewrite (sum_rel_and M classic).
    setoid_rewrite IHt. cbn [epn_lift_slots er_extend sum_rel_denote sum_rel_term].
    destruct n; cbn [er_term_denote er_unary]; firstorder.
  - rewrite (epn_ex_denote M classic).
    setoid_rewrite (epn_ex_denote M classic).
    repeat setoid_rewrite (sum_rel_and M classic).
    setoid_rewrite IHt1. setoid_rewrite IHt2.
    cbn [epn_lift_slots er_extend sum_rel_denote sum_rel_term].
    destruct n; cbn [er_term_denote er_binary]; firstorder.
Qed.

Lemma epn_binary_atom_denote M (classic : sum_classical) ordered a b f rho :
  sum_rel_denote M (fun _ => True) rho (epn_binary_atom ordered a b f) <->
  exists x y, er_term_denote M (fun i => rho (f i)) a x /\
    er_term_denote M (fun i => rho (f i)) b y /\
    (if ordered then er_order M x y else er_equality M x y).
Proof.
  unfold epn_binary_atom. rewrite (epn_ex_denote M classic).
  setoid_rewrite (epn_ex_denote M classic).
  repeat setoid_rewrite (sum_rel_and M classic).
  setoid_rewrite (epn_term_graph_denote M classic).
  cbn [epn_lift_slots er_extend].
  destruct ordered; cbn [le sum_rel_denote sum_rel_term]; firstorder.
Qed.

Theorem epn_formula_denote M (classic : sum_classical) (A : er_algebra M) p :
  formula_wf TEA p = true -> forall f rho,
  sum_rel_denote M (fun _ => True) rho (epn_formula p f) <->
  er_formula_denote M (fun i => rho (f i)) p.
Proof.
  induction p; intros Hp f rho; cbn [formula_wf] in Hp.
  - apply (epn_binary_atom_denote M classic false).
  - discriminate.
  - destruct n; [apply (epn_binary_atom_denote M classic true)|discriminate].
  - discriminate.
  - apply andb_true_iff in Hp as [Hp Hq].
    cbn [epn_formula sum_rel_denote er_formula_denote].
    now rewrite (IHp1 Hp f rho), (IHp2 Hq f rho).
  - cbn [epn_formula sum_rel_denote er_formula_denote]. now rewrite (IHp Hp f rho).
  - cbn [epn_formula sum_rel_denote er_formula_denote]. split; intros H x.
    + specialize (H x I). apply (proj1 (IHp Hp (epn_under f) (er_extend M x rho))) in H.
      refine (proj1 (er_formula_valuation_proper M A p _ _ _) H).
      intros [|i]; apply er_eq_refl, A.
    + intros _. apply (proj2 (IHp Hp (epn_under f) (er_extend M x rho))).
      refine (proj2 (er_formula_valuation_proper M A p _ _ _) (H x)).
      intros [|i]; apply er_eq_refl, A.
Qed.

Theorem epn_delta0_checked_denote M (classic : sum_classical) (A : er_algebra M)
    p q rho : epn_delta0_checked p = Some q ->
  (sum_rel_denote M (fun _ => True) rho q <-> er_formula_denote M rho p).
Proof.
  intro H. apply epn_delta0_checked_exact in H as [Hp ->].
  unfold delta0b in Hp. apply andb_true_iff in Hp as [Hw _].
  exact (epn_formula_denote M classic A p Hw (fun i => i) rho).
Qed.

Theorem epn_all_language n p : formula_wf TPred p = true ->
  formula_wf TPred (epn_all n p) = true.
Proof. intro H. induction n; cbn [epn_all formula_wf]; assumption. Qed.
Theorem epn_ex_language n p : formula_wf TPred p = true ->
  formula_wf TPred (epn_ex n p) = true.
Proof. intro H. induction n; cbn [epn_ex Ex formula_wf]; assumption. Qed.
Theorem epn_negative_matrix n p : boundedb p = true ->
  pi1_matrixb (epn_negative_sentence n p) = true.
Proof.
  intro H. unfold epn_negative_sentence. induction n.
  - cbn [epn_all pi1_matrixb boundedb]. rewrite H. reflexivity.
  - cbn [epn_all pi1_matrixb]. rewrite IHn. now rewrite orb_true_r.
Qed.

Print Assumptions epn_term_graph_denote.
Print Assumptions epn_formula_denote.
Print Assumptions epn_delta0_checked_denote.
Print Assumptions epn_delta0_checked_guards.
Print Assumptions epn_negative_matrix.
