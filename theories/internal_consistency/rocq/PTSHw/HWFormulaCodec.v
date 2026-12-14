(** Encode the predicate-only arithmetic matrix in Hw's native TPred language.
    A slot map renames free variables. The anchor supplies a term for false
    in this language without constants. Both move under every binder. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  ArithmeticSemantics EAInterpretation.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticFormulaScopes.

Module EA := ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Module Scope := ArithmeticFormulaScopes.ArithmeticFormulaScopes.
Open Scope nat_scope.

Definition atom (a : EA.predicate) (slot : nat -> nat) : formula :=
  let v := fun i => Var (slot i) in
  match a with
  | EA.PEq x y => Eq (v x) (v y)
  | EA.PLe x y => le (v x) (v y)
  | EA.PZero x => Rel1 0 (v x)
  | EA.PSucc x y => Rel2 1 (v x) (v y)
  | EA.PAdd x y z => Rel3 0 (v x) (v y) (v z)
  | EA.PMul x y z => Rel3 1 (v x) (v y) (v z)
  | EA.PExp x y => Rel2 2 (v x) (v y)
  end.

Fixpoint matrix (p : EA.pformula) (slot : nat -> nat) (anchor : nat) : formula :=
  match p with
  | EA.Atom a => atom a slot
  | EA.PBot => Not (Eq (Var anchor) (Var anchor))
  | EA.PImp a b => Imp (matrix a slot anchor) (matrix b slot anchor)
  | EA.PAnd a b => And (matrix a slot anchor) (matrix b slot anchor)
  | EA.POr a b => Or (matrix a slot anchor) (matrix b slot anchor)
  | EA.PAll i a => bounded_forall (Var (slot i)) (matrix a (up_ren slot) (S anchor))
  | EA.PEx i a => bounded_exists (Var (slot i)) (matrix a (up_ren slot) (S anchor))
  end.

Theorem matrix_language p : forall slot anchor,
  formula_wf TPred (matrix p slot anchor) = true.
Proof.
  induction p; intros; cbn [matrix And Or bounded_exists bounded_forall formula_wf];
    rewrite ?IHp1, ?IHp2, ?IHp; try reflexivity.
  destruct p; reflexivity.
Qed.

Theorem matrix_bounded p : forall slot anchor, bounded (matrix p slot anchor).
Proof.
  induction p; intros; cbn [matrix].
  - destruct p; constructor.
  - apply B_Not, B_Eq.
  - apply B_Imp; auto.
  - apply arithmetic_bounded_and; auto.
  - apply B_Imp; [apply B_Not|]; auto.
  - apply bounded_forall_bounded, IHp.
  - apply bounded_exists_bounded, IHp.
Qed.

Lemma lift_slots n m slot : (forall i, i < n -> slot i < m) ->
  forall i, i < S n -> up_ren slot i < S m.
Proof. intros H [|i] Hi; cbn [up_ren]; [lia|apply -> Nat.succ_lt_mono; apply H; lia]. Qed.

Theorem matrix_scoped p : forall n m slot anchor, Scope.predicate_scope n p ->
  (forall i, i < n -> slot i < m) -> anchor < m ->
  scoped m (matrix p slot anchor) = true.
Proof.
  induction p; intros n' m slot anchor Hp Hs Ha;
    cbn [Scope.predicate_scope] in Hp; cbn [matrix].
  - destruct p; cbn [Scope.atom_scope] in Hp; cbn [atom le scoped scoped_term];
      repeat rewrite andb_true_iff; repeat split; apply Nat.ltb_lt, Hs; tauto.
  - cbn [scoped scoped_term]; rewrite (proj2 (Nat.ltb_lt _ _) Ha); reflexivity.
  - cbn [scoped]; apply andb_true_iff; split; [eapply IHp1|eapply IHp2]; eauto; tauto.
  - cbn [And scoped]; apply andb_true_iff; split; [eapply IHp1|eapply IHp2]; eauto; tauto.
  - cbn [Or scoped]; apply andb_true_iff; split; [eapply IHp1|eapply IHp2]; eauto; tauto.
  - apply bounded_forall_scoped; [apply Nat.ltb_lt, Hs; tauto|].
    eapply IHp; [exact (proj2 Hp)|apply lift_slots, Hs|lia].
  - apply bounded_exists_scoped; [apply Nat.ltb_lt, Hs; tauto|].
    eapply IHp; [exact (proj2 Hp)|apply lift_slots, Hs|lia].
Qed.

(** Every TPred term is a variable. This substitution law permits arbitrary
    simultaneous variable replacements, including non-injective ones. *)
Theorem matrix_ren p : forall rho slot dest anchor,
  (forall i, rho (slot i) = dest i) ->
  ren rho (matrix p slot anchor) = matrix p dest (rho anchor).
Proof.
  induction p; intros rho slot dest anchor H; cbn [matrix].
  - destruct p; cbn [atom le ren ren_term]; now rewrite !H.
  - reflexivity.
  - cbn [ren]; now rewrite (IHp1 rho slot dest anchor H), (IHp2 rho slot dest anchor H).
  - cbn [And ren]; now rewrite (IHp1 rho slot dest anchor H), (IHp2 rho slot dest anchor H).
  - cbn [Or ren]; now rewrite (IHp1 rho slot dest anchor H), (IHp2 rho slot dest anchor H).
  - rewrite bounded_forall_ren; cbn [ren_term]; rewrite H. f_equal.
    apply (IHp (up_ren rho)); intros [|i]; cbn [up_ren]; congruence.
  - rewrite bounded_exists_ren; cbn [ren_term]; rewrite H. f_equal.
    apply (IHp (up_ren rho)); intros [|i]; cbn [up_ren]; congruence.
Qed.

Theorem matrix_subst p rho slot anchor :
  subst (fun i => Var (rho i)) (matrix p slot anchor) =
  matrix p (fun i => rho (slot i)) (rho anchor).
Proof. rewrite <- ren_as_subst; apply matrix_ren; reflexivity. Qed.

Local Abbreviation sat := predicate_arithmetic_denote.

Lemma pred_forall rho t p :
  sat rho (bounded_forall t p) <->
  forall x, (x <= term_denote rho t)%N -> sat (extend_valuation x rho) p.
Proof.
  cbn [bounded_forall le predicate_arithmetic_denote term_denote].
  now setoid_rewrite term_denote_lift.
Qed.

Lemma pred_exists rho t p :
  (forall x, decidable (sat (extend_valuation x rho) p)) ->
  (sat rho (bounded_exists t p) <->
   exists x, (x <= term_denote rho t)%N /\ sat (extend_valuation x rho) p).
Proof.
  intro HD. cbn [bounded_exists le predicate_arithmetic_denote term_denote].
  setoid_rewrite term_denote_lift. now apply bounded_not_all_not.
Qed.

Lemma atom_dec a slot rho : decidable (sat rho (atom a slot)).
Proof.
  destruct a; cbn [atom le predicate_arithmetic_denote term_denote];
    first [apply N.eq_dec | apply arithmetic_le_dec].
Qed.

Lemma matrix_dec p : forall slot anchor rho, decidable (sat rho (matrix p slot anchor)).
Proof.
  induction p; intros; cbn [matrix].
  - apply atom_dec.
  - right; cbn; tauto.
  - apply trace_decidable_imp; auto.
  - apply decidable_not, trace_decidable_imp; [apply IHp1|apply decidable_not, IHp2].
  - apply trace_decidable_imp; [apply decidable_not, IHp1|apply IHp2].
  - apply (decidable_iff (pred_forall _ _ _)), bounded_N_forall_dec; intro; apply IHp.
  - apply (decidable_iff (pred_exists _ _ _ (fun _ => IHp _ _ _))).
    apply bounded_N_exists_dec; intro; apply IHp.
Qed.

Definition valuation_agrees (rho : valuation) (slot v : nat -> nat) :=
  forall i, rho (slot i) = N.of_nat (v i).

Lemma extend_agrees rho slot v x : valuation_agrees rho slot v ->
  valuation_agrees (extend_valuation (N.of_nat x) rho) (up_ren slot) (EA.extend x v).
Proof. intros H [|i]; [reflexivity|apply H]. Qed.

Lemma atom_standard a rho slot v : valuation_agrees rho slot v ->
  (sat rho (atom a slot) <-> EA.holds v (EA.embed_atom a)).
Proof.
  intro H. destruct a; cbn [atom le predicate_arithmetic_denote term_denote
    EA.holds EA.embed_atom EA.term_value]; rewrite !H;
    rewrite <- ?Nat2N.inj_succ, <- ?Nat2N.inj_add, <- ?Nat2N.inj_mul;
    try lia.
  change ((N.of_nat 2 ^ N.of_nat (v n) = N.of_nat (v n0))%N <-> 2 ^ v n = v n0).
  rewrite <- Nat2N.inj_pow; lia.
Qed.

(** Finite bounded decisions justify the negative encodings constructively.
    The statement allows any assignment of slots agreeing on the arithmetic
    variables. In particular, the anchor may have any value. *)
Theorem matrix_standard p : forall slot anchor rho v, valuation_agrees rho slot v ->
  (sat rho (matrix p slot anchor) <-> EA.holds v (EA.embed p)).
Proof.
  induction p as [a| |p IHp q IHq|p IHp q IHq|p IHp q IHq|b p IH|b p IH];
    intros slot anchor rho v Hv; cbn [matrix EA.embed].
  - now apply atom_standard.
  - cbn; tauto.
  - cbn [predicate_arithmetic_denote EA.holds].
    now rewrite (IHp slot anchor rho v Hv), (IHq slot anchor rho v Hv).
  - cbn [And predicate_arithmetic_denote EA.holds].
    pose proof (IHp slot anchor rho v Hv); pose proof (IHq slot anchor rho v Hv).
    destruct (matrix_dec p slot anchor rho), (matrix_dec q slot anchor rho); tauto.
  - cbn [Or predicate_arithmetic_denote EA.holds].
    pose proof (IHp slot anchor rho v Hv); pose proof (IHq slot anchor rho v Hv).
    destruct (matrix_dec p slot anchor rho); tauto.
  - rewrite pred_forall. cbn [term_denote EA.BAll EA.holds EA.shift_term
      EA.rename_term EA.term_value EA.extend]. rewrite Hv.
    split.
    + intros H x Hx. apply (proj1 (IH _ (S anchor) _ _ (extend_agrees _ _ _ x Hv))).
      apply H; lia.
    + intros H y Hy. rewrite <- (N2Nat.id y) in *.
      apply (proj2 (IH _ (S anchor) _ _ (extend_agrees _ _ _ (N.to_nat y) Hv))).
      apply H; lia.
  - rewrite pred_exists by (intro; apply matrix_dec).
    cbn [term_denote EA.BEx EA.holds EA.shift_term EA.rename_term EA.term_value EA.extend].
    rewrite Hv. split.
    + intros [y [Hy Hp]]. exists (N.to_nat y); split; [lia|].
      apply (proj1 (IH _ (S anchor) _ _ (extend_agrees _ _ _ (N.to_nat y) Hv))).
      now rewrite N2Nat.id.
    + intros [x [Hx Hp]]. exists (N.of_nat x); split; [lia|].
      now apply (proj2 (IH _ (S anchor) _ _ (extend_agrees _ _ _ x Hv))).
Qed.

Print Assumptions matrix_language.
Print Assumptions matrix_bounded.
Print Assumptions matrix_scoped.
Print Assumptions matrix_ren.
Print Assumptions matrix_subst.
Print Assumptions matrix_standard.
