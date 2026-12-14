(** Ordinary semantics with an explicit equality predicate. Structures assert
    no equality or set axioms; [hs_model] requires exactly the accepted H axiom
    instances, and the setoid laws are consequences of those instances. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories.
Unset Implicit Arguments.

Record h_setoid_structure : Type := {
  hs_carrier : Type;
  hs_equality : hs_carrier -> hs_carrier -> Prop;
  hs_membership : hs_carrier -> hs_carrier -> Prop;
  hs_hierarchy : hs_carrier -> hs_carrier;
  hs_default : hs_carrier
}.
Arguments hs_equality _ _ _ : clear implicits.
Arguments hs_membership _ _ _ : clear implicits.
Arguments hs_hierarchy _ _ : clear implicits.
Arguments hs_default _ : clear implicits.

Definition hs_valuation (M : h_setoid_structure) := nat -> hs_carrier M.
Definition hs_extend (M : h_setoid_structure) (x : hs_carrier M)
    (rho : hs_valuation M) : hs_valuation M :=
  fun k => match k with 0 => x | S j => rho j end.
Arguments hs_extend _ _ _ _ : clear implicits.

Fixpoint hs_term_denote (M : h_setoid_structure) (rho : hs_valuation M) (t : term)
    : hs_carrier M :=
  match t with
  | Var k => rho k
  | Fn0 _ => hs_default M
  | Fn1 f a => match f with 0 => hs_hierarchy M (hs_term_denote M rho a)
                            | _ => hs_default M end
  | Fn2 _ _ _ => hs_default M
  end.
Arguments hs_term_denote M rho t : clear implicits.

Fixpoint hs_formula_denote (M : h_setoid_structure) (rho : hs_valuation M) (p : formula)
    : Prop :=
  match p with
  | Eq a b => hs_equality M (hs_term_denote M rho a) (hs_term_denote M rho b)
  | Rel1 _ _ => False
  | Rel2 r a b => if Nat.eqb r 0 then
      hs_membership M (hs_term_denote M rho a) (hs_term_denote M rho b) else False
  | Rel3 _ _ _ _ => False
  | Imp p q => hs_formula_denote M rho p -> hs_formula_denote M rho q
  | Not p => ~ hs_formula_denote M rho p
  | All p => forall x, hs_formula_denote M (hs_extend M x rho) p
  end.
Arguments hs_formula_denote M rho p : clear implicits.

Definition hs_model (M : h_setoid_structure) : Prop :=
  forall a p, axiom_formula TH a = Some p ->
    forall rho, hs_formula_denote M rho p.

Theorem hs_term_denote_ext M rho tau t :
  (forall x, rho x = tau x) -> hs_term_denote M rho t = hs_term_denote M tau t.
Proof. intro H. induction t; cbn; try congruence. destruct n; cbn; congruence. Qed.

Theorem hs_term_denote_ren M rho f t :
  hs_term_denote M rho (ren_term f t) = hs_term_denote M (fun x => rho (f x)) t.
Proof. induction t; cbn; try congruence. destruct n; cbn; congruence. Qed.

Theorem hs_term_denote_subst M rho sigma t :
  hs_term_denote M rho (subst_term sigma t) =
  hs_term_denote M (fun x => hs_term_denote M rho (sigma x)) t.
Proof. induction t; cbn; try congruence. destruct n; cbn; congruence. Qed.

Theorem hs_formula_denote_ext M rho tau p :
  (forall x, rho x = tau x) ->
  (hs_formula_denote M rho p <-> hs_formula_denote M tau p).
Proof.
  revert rho tau. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho tau H; cbn; try tauto.
  - now rewrite (@hs_term_denote_ext M rho tau a H), (@hs_term_denote_ext M rho tau b H).
  - destruct (Nat.eqb r 0); [|tauto].
    now rewrite (@hs_term_denote_ext M rho tau a H), (@hs_term_denote_ext M rho tau b H).
  - rewrite (IHp rho tau H), (IHq rho tau H). tauto.
  - rewrite (IHp rho tau H). tauto.
  - split; intros Hp x; apply (IHp (hs_extend M x rho) (hs_extend M x tau));
      [intros [|k]; cbn; auto|apply Hp|intros [|k]; cbn; auto|apply Hp].
Qed.

Theorem hs_formula_denote_ren M rho f p :
  hs_formula_denote M rho (ren f p) <->
  hs_formula_denote M (fun x => rho (f x)) p.
Proof.
  revert rho f. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho f; cbn; try tauto.
  - now rewrite !hs_term_denote_ren.
  - destruct (Nat.eqb r 0); [now rewrite !hs_term_denote_ren|tauto].
  - now rewrite IHp, IHq.
  - now rewrite IHp.
  - split; intros H x; specialize (H x).
    + apply (proj1 (IHp _ _)) in H. eapply hs_formula_denote_ext; [|exact H].
      intros [|k]; reflexivity.
    + apply (proj2 (IHp _ _)). eapply hs_formula_denote_ext; [|exact H].
      intros [|k]; reflexivity.
Qed.

Theorem hs_formula_denote_subst M rho sigma p :
  hs_formula_denote M rho (subst sigma p) <->
  hs_formula_denote M (fun x => hs_term_denote M rho (sigma x)) p.
Proof.
  revert rho sigma. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho sigma; cbn; try tauto.
  - now rewrite !hs_term_denote_subst.
  - destruct (Nat.eqb r 0); [now rewrite !hs_term_denote_subst|tauto].
  - now rewrite IHp, IHq.
  - now rewrite IHp.
  - split; intros H x; specialize (H x).
    + apply (proj1 (IHp _ _)) in H. eapply hs_formula_denote_ext; [|exact H].
      intros [|k]; cbn; [reflexivity|]. now rewrite hs_term_denote_ren.
    + apply (proj2 (IHp _ _)). eapply hs_formula_denote_ext; [|exact H].
      intros [|k]; cbn; [reflexivity|]. now rewrite hs_term_denote_ren.
Qed.

Theorem hs_provable_sound M : hs_model M -> forall p,
  Provable TH p -> forall rho, hs_formula_denote M rho p.
Proof.
  intros HM p H. induction H; intro rho.
  - eapply HM; eauto.
  - exact (IHderives1 rho (IHderives2 rho)).
  - intros x. apply IHderives.
Qed.

Theorem hs_model_reflexive M : hs_model M -> forall x, hs_equality M x x.
Proof.
  intros HM x. exact (HM (LEqRefl (Var 0)) _ eq_refl (fun _ => x)).
Qed.

Theorem hs_model_euclidean M : hs_model M -> forall x y z,
  hs_equality M x y -> hs_equality M x z -> hs_equality M y z.
Proof.
  intros HM x y z. exact (HM (LEqEuclid (Var 0) (Var 1) (Var 2)) _ eq_refl
    (fun n => match n with 0 => x | 1 => y | _ => z end)).
Qed.

Theorem hs_model_symmetric M : hs_model M -> forall x y,
  hs_equality M x y -> hs_equality M y x.
Proof. intros HM x y H. eapply hs_model_euclidean; [exact HM|exact H|].
  now apply hs_model_reflexive. Qed.

Theorem hs_model_transitive M : hs_model M -> forall x y z,
  hs_equality M x y -> hs_equality M y z -> hs_equality M x z.
Proof. intros HM x y z H1 H2. eapply hs_model_euclidean;
  [exact HM|eapply hs_model_symmetric; eassumption|exact H2]. Qed.

Theorem hs_model_hierarchy_congruent M : hs_model M -> forall x y,
  hs_equality M x y -> hs_equality M (hs_hierarchy M x) (hs_hierarchy M y).
Proof.
  intros HM x y. exact (HM (LFn1 0 (Var 0) (Var 1)) _ eq_refl
    (fun n => match n with 0 => x | _ => y end)).
Qed.

Print Assumptions hs_formula_denote_subst.
Print Assumptions hs_provable_sound.
Print Assumptions hs_model_reflexive.
Print Assumptions hs_model_transitive.
