(** A compositional translation for each externally fixed, enumerated model.
    All object quantifiers range over the literal R numeral initial segment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Hw Require Syntax Theories HSetoidSemantics.
From AppendixA Require FiniteModel FiniteCodes.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Module Sema := HSetoidSemantics.
Module M := FiniteModel.

Fixpoint some_row {X n} (xs : list X) (F : X -> formula n) :=
  match xs with [] => falsity | x::ys => disjunction (F x) (some_row ys F) end.

Lemma row_yes {X n} Γ xs (F : X -> formula n) x :
  In x xs -> derives Γ (F x) -> derives Γ (some_row xs F).
Proof. induction xs; intros Hin D; [contradiction|].
  destruct Hin as [<-|Hin]; [now apply disjunction_left|apply disjunction_right; now apply IHxs]. Qed.

Lemma row_no {X n} Γ xs (F : X -> formula n) :
  (forall x, In x xs -> derives Γ (neg (F x))) -> derives Γ (neg (some_row xs F)).
Proof.
  induction xs as [|x xs IH]; intro D; apply implication_intro; [apply here_rule|].
  eapply disjunction_elim; [apply here_rule| |].
  - eapply implication_elim; [apply under, under, D; now left|apply here_rule].
  - eapply implication_elim; [apply under, under, IH; intros; apply D; now right|apply here_rule].
Qed.

Lemma subst_rows {X n q} (s : Fin n -> term q) xs (F : X -> formula n) G :
  (forall x, fsubst s (F x) = G x) -> fsubst s (some_row xs F) = some_row xs G.
Proof. intros E; induction xs; cbn; congruence. Qed.

Definition reports {n} Γ (A : formula n) P :=
  (P -> derives Γ A) /\ (~P -> derives Γ (neg A)).

Lemma false_report {n} Γ : @reports n Γ falsity False.
Proof. split; [tauto|intro; apply implication_intro, here_rule]. Qed.

Lemma imp_report {n} Γ (A B : formula n) (P Q : Prop) :
  {P}+{~P} -> reports Γ A P -> reports Γ B Q ->
  reports Γ (implication A B) (P -> Q).
Proof.
  intros dec [PA NA] [PB NB]; split.
  - intros H; apply implication_intro; destruct dec as [p|np].
    + apply under, PB, H; assumption.
    + apply source_ex_falso; eapply implication_elim; [apply under, NA; exact np|apply here_rule].
  - intros H; destruct dec as [p|np]; [|exfalso; tauto].
    apply implication_intro; eapply implication_elim; [apply under, NB; tauto|].
    eapply implication_elim; [apply here_rule|apply under, PA; assumption].
Qed.

Definition push {X} (x : X) (v : nat -> X) i := match i with 0 => x | S j => v j end.
Definition bind_env {n} (env : nat -> term n) :=
  push (variable fzero) (fun i => trename fsucc (env i)).

Section Level.
Variable m : nat.
Local Abbreviation elt := (M.element m).
Local Abbreviation code := (M.val m).
Local Abbreviation enum := (M.elements m).
Local Abbreviation model := (M.model m).
Local Abbreviation cutoff := (Nat.pred (FiniteCodes.tower (S m))).

(** The continuation is the row to emit for the value of the H term.
    Variables dispatch by R numeral equality. Native hierarchy and default
    symbols dispatch by their finite operation tables. *)
Fixpoint read_term {n} (env : nat -> term n) t (K : elt -> formula n) :=
  match t with
  | H.Var i => some_row enum (fun a => conjunction (equal (env i) (numeral (code a))) (K a))
  | H.Fn1 0 u => read_term env u (fun a => K (M.level m a))
  | _ => K (M.base m)
  end.

Definition edge {n} (a b : elt) : formula n :=
  if Nat.testbit (code b) (code a) then equal zero zero else falsity.

Fixpoint compile {n} (env : nat -> term n) p : formula n :=
  match p with
  | H.Eq t u => read_term env t (fun a => read_term env u (fun b => equal (numeral (code a)) (numeral (code b))))
  | H.Rel2 0 t u => read_term env t (fun a => read_term env u (edge a))
  | H.Imp p q => implication (compile env p) (compile env q)
  | H.Not p => neg (compile env p)
  | H.All p => universal (implication (less_equal (variable fzero) (numeral cutoff)) (compile (bind_env env) p))
  | _ => falsity
  end.

Lemma read_subst {n q} (s : Fin n -> term q) env tau t K L :
  (forall i, tsubst s (env i) = tau i) ->
  (forall a, fsubst s (K a) = L a) ->
  fsubst s (read_term env t K) = read_term tau t L.
Proof.
  revert K L; induction t; intros K L E F; cbn [read_term]; try apply F.
  - apply subst_rows; intro a; cbn; now rewrite E, subst_numeral, F.
  - destruct n0; [apply IHt; auto|apply F].
Qed.

Lemma lift_term {n q} (s : Fin n -> term q) t :
  tsubst (lift_sub s) (trename fsucc t) = trename fsucc (tsubst s t).
Proof. induction t; cbn; congruence. Qed.

Lemma compile_subst {n q} (s : Fin n -> term q) env tau p :
  (forall i, tsubst s (env i) = tau i) -> fsubst s (compile env p) = compile tau p.
Proof.
  revert n q s env tau; induction p; intros d q s env tau E; cbn [compile fsubst neg]; try reflexivity.
  - apply read_subst; [exact E|intro a]; apply read_subst; [exact E|intro b].
    cbn; now rewrite !subst_numeral.
  - destruct n; [|reflexivity]; apply read_subst; [exact E|intro a]; apply read_subst; [exact E|intro b].
    unfold edge; destruct (Nat.testbit _ _); reflexivity.
  - now rewrite (IHp1 _ _ _ _ _ E), (IHp2 _ _ _ _ _ E).
  - now rewrite (IHp _ _ _ _ _ E).
  - rewrite subst_numeral; f_equal; f_equal; apply IHp.
    intros [|i]; [reflexivity|]; unfold bind_env, push; now rewrite lift_term, E.
Qed.

Definition names {n} (rho : nat -> elt) i := @numeral n (code (rho i)).

Lemma read_report {n} Γ rho t (K : elt -> formula n) (P : elt -> Prop) :
  (forall a, reports Γ (K a) (P a)) ->
  reports Γ (read_term (names rho) t K) (P (Sema.hs_term_denote model rho t)).
Proof.
  revert K P; induction t; intros K P F; cbn [read_term Sema.hs_term_denote]; try apply F.
  - split.
    + intro H; apply (row_yes _ _ _ (rho n0)); [apply M.elements_cover|].
      apply conjunction_intro; [apply equality_refl|now apply F].
    + intro H; apply row_no; intros a Ha; apply implication_intro.
      destruct (M.eq_dec m (rho n0) a) as [<-|Ne].
      * eapply implication_elim; [apply under, (proj2 (F (rho n0))); exact H|].
        eapply conjunction_right, here_rule.
      * apply (implication_elim _ _ (equal (numeral (code (rho n0))) (numeral (code a)))); [apply theory, ax_neq; intro E; apply Ne, M.ext; exact E|].
        eapply conjunction_left, here_rule.
  - destruct n0; [apply (IHt _ (fun a => P (M.level m a))); auto|apply F].
Qed.

Lemma eq_report {n} Γ (a b : elt) :
  @reports n Γ (equal (numeral (code a)) (numeral (code b))) (a = b).
Proof. split; [intros ->; apply equality_refl|intro H; apply theory, ax_neq; intro E; apply H,M.ext,E]. Qed.
Lemma edge_report {n} Γ a b : @reports n Γ (edge a b) (M.inc m a b).
Proof.
  unfold edge, M.inc, FiniteCodes.member; destruct (Nat.testbit _ _); split; intros H.
  - apply equality_refl.
  - exfalso; auto.
  - discriminate.
  - apply implication_intro, here_rule.
Qed.

Definition body {n} rho p := compile (bind_env (@names n rho)) p.

Lemma body_at_name {n} rho p a :
  instantiate (@body n rho p) (numeral (code a)) =
  compile (names (Sema.hs_extend model a rho)) p.
Proof.
  unfold body, instantiate; apply compile_subst; intros [|i]; [reflexivity|].
  unfold bind_env, push, names, Sema.hs_extend; now rewrite rename_numeral, subst_numeral.
Qed.

Lemma body_at_variable {n} rho p :
  instantiate (@body (S n) rho p) (variable fzero) = @body n rho p.
Proof.
  unfold body, instantiate; apply compile_subst; intros [|i]; [reflexivity|].
  unfold bind_env, push, names; now rewrite !rename_numeral, subst_numeral.
Qed.

Lemma counterexample rho p :
  ~(forall a, Sema.hs_formula_denote model (Sema.hs_extend model a rho) p) ->
  exists a, ~ Sema.hs_formula_denote model (Sema.hs_extend model a rho) p.
Proof.
  intro N; set (P := fun a => Sema.hs_formula_denote model (Sema.hs_extend model a rho) p).
  assert (D : forall a, {~ P a}+{~~ P a}).
  { intro a; destruct (M.sat_dec m p (Sema.hs_extend model a rho)); unfold P; tauto. }
  destruct (Exists_dec (fun a => ~ P a) enum D) as [Y|No].
  - apply Exists_exists in Y as [a [_ Ha]]; exists a; exact Ha.
  - exfalso; apply N; intro a; destruct (M.sat_dec m p (Sema.hs_extend model a rho)); auto.
    exfalso; apply No, Exists_exists; exists a; split; [apply M.elements_cover|assumption].
Qed.

Theorem diagram_report p : forall n Γ rho,
  @reports n Γ (compile (names rho) p) (Sema.hs_formula_denote model rho p).
Proof.
  induction p as [t u|r t|r t u|r t u v|p IH q JH|p IH|p IH];
    intros n Γ rho; cbn [compile Sema.hs_formula_denote].
  - apply (read_report _ _ _ _ (fun a => a = Sema.hs_term_denote model rho u)).
    intro a; apply (read_report _ _ _ _ (fun b => a = b)); intro b; apply eq_report.
  - apply false_report.
  - destruct r; [|apply false_report].
    apply (read_report _ _ _ _ (fun a => M.inc m a (Sema.hs_term_denote model rho u))).
    intro a; apply (read_report _ _ _ _ (M.inc m a)); apply edge_report.
  - apply false_report.
  - apply imp_report; auto using M.sat_dec.
  - apply imp_report; auto using M.sat_dec, false_report.
  - split.
    + intro H; apply universal_intro, implication_intro.
      change (derives (less_equal (variable fzero) (numeral cutoff) :: map (frename fsucc) Γ) (@body n rho p)); rewrite <- body_at_variable.
      apply (bound_instance _ cutoff); [apply here_rule|].
      intros i Hi; pose proof (FiniteCodes.tower_step m).
      assert (E : code (M.box m i) = i) by (apply M.unbox; lia).
      rewrite <- E, body_at_name; apply (proj1 (IH _ _ _)), H.
    + intro N; destruct (counterexample rho p N) as [a Ha]; apply implication_intro.
      pose (G := less_equal (variable (@fzero n)) (numeral cutoff)).
      pose proof (universal_elim n _ (implication G (body rho p)) (numeral (code a))
        (here_rule Γ (universal (implication G (body rho p))))) as U.
      change (derives (universal (implication G (body rho p)) :: Γ) (implication (less_equal (numeral (code a))
        (tsubst (fin_match (numeral (code a)) variable) (numeral cutoff)))
        (instantiate (body rho p) (numeral (code a))))) in U.
      rewrite subst_numeral, body_at_name in U.
      eapply implication_elim; [apply (proj2 (IH _ _ (Sema.hs_extend model a rho))); exact Ha|].
      eapply implication_elim; [exact U|apply numeral_order; pose proof (M.bound m a); lia].
Qed.

Definition sentence rho p := @compile 0 (names rho) p.

Theorem fixed_level_diagram rho p :
  (Sema.hs_formula_denote model rho p -> derives [] (sentence rho p)) /\
  (~ Sema.hs_formula_denote model rho p -> derives [] (neg (sentence rho p))).
Proof. apply diagram_report. Qed.
End Level.

Theorem fragment_deductions tags :
  let m := M.fragment_height tags in
  forall tag, In tag tags -> forall p, Theories.axiom_formula Theories.THFinite tag = Some p ->
  forall rho, derives [] (sentence m rho p).
Proof. cbn zeta; intros tag Hin p H rho; apply (proj1 (fixed_level_diagram _ _ _)).
  eapply M.axiom_valid; [apply M.height_member; exact Hin|exact H]. Qed.

Theorem theorem_deductions p : Theories.Provable Theories.THFinite p ->
  exists b, forall m, b <= m -> forall rho, derives [] (sentence m rho p).
Proof. intros D; destruct (M.theorem_height p D) as [b H]; exists b.
  intros; apply (proj1 (fixed_level_diagram _ _ _)), H; assumption. Qed.

Print Assumptions compile_subst.
Print Assumptions diagram_report.
Print Assumptions fixed_level_diagram.
Print Assumptions fragment_deductions.
Print Assumptions theorem_deductions.
