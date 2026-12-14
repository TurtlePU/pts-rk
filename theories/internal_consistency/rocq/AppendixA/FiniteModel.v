(** Local finite satisfiability in the restored Hw semantics. The carrier of
    model k lists exactly the codes of V_(k+1), including ordinal k. *)
From Stdlib Require Import Arith.PeanoNat Arith.Peano_dec Arith.Compare_dec Lists.List Bool.Bool Lia.
From Hw Require Import Syntax Theories HSetoidSemantics.
From AppendixA Require Import FiniteCodes.
Import ListNotations.
Section Level.
Variable k : nat.
Local Abbreviation size := (tower (S k)).
Definition element := {x : nat | x < size}.
Definition val (a : element) := proj1_sig a.
Lemma bound a : val a < size.
Proof. exact (proj2_sig a). Qed.
Lemma ext a b : val a = val b -> a = b.
Proof. destruct a as [a Ha], b as [b Hb]; cbn; intros ->; f_equal; apply le_unique. Qed.
Definition base : element := exist _ 0 (Nat.le_lt_trans _ _ _ (Nat.le_0_l _) (tower_step k)).
Definition box i : element := match lt_dec i size with left h => exist _ i h | right _ => base end.
Lemma unbox i : i < size -> val (box i) = i.
Proof. intro H; unfold box; destruct (lt_dec i size); [reflexivity|lia]. Qed.
Definition elements := map box (seq 0 size).
Theorem elements_cover a : In a elements.
Proof.
  apply in_map_iff; exists (val a); split; [apply ext, unbox, bound|].
  apply in_seq; pose proof (bound a); lia.
Qed.
Theorem elements_nodup : NoDup elements.
Proof.
  assert (H : forall xs, NoDup xs -> (forall i, In i xs -> i < size) -> NoDup (map box xs)).
  { intros xs Hxs; induction Hxs; intros Hrange; cbn; constructor.
    - intros Hin; apply in_map_iff in Hin as [y [E Hy]].
      apply (f_equal val) in E; rewrite !unbox in E by (apply Hrange; cbn; auto).
      congruence.
    - apply IHHxs; intros; apply Hrange; now right. }
  apply H; [apply seq_NoDup|intros i Hi; apply in_seq in Hi; lia].
Qed.

Definition level (a : element) : element := exist _ (hull (S k) (val a)) (hull_bound _ _ (bound a)).
Definition inc (x a : element) := member (val x) (val a).
Definition model : h_setoid_structure :=
  {| hs_carrier := element; hs_equality := @eq element; hs_membership := inc;
     hs_hierarchy := level; hs_default := base |}.
Local Abbreviation sat := (hs_formula_denote model).
Local Abbreviation tm := (hs_term_denote model).
Local Abbreviation extend := (hs_extend model).
Lemma eq_dec (a b : element) : {a = b}+{a <> b}.
Proof. destruct (Nat.eq_dec (val a) (val b)); [left; now apply ext|right; congruence]. Defined.

Definition sat_dec p : forall rho, {sat rho p}+{~sat rho p}.
Proof.
  induction p; intro rho.
  - apply eq_dec.
  - right; tauto.
  - cbn [hs_formula_denote]; destruct (n =? 0); [|right; tauto].
    unfold inc, member; apply Bool.bool_dec.
  - right; tauto.
  - destruct (IHp1 rho), (IHp2 rho); cbn [hs_formula_denote]; (left + right); tauto.
  - destruct (IHp rho); cbn [hs_formula_denote]; (left + right); tauto.
  - destruct (Forall_dec (fun x => sat (extend x rho) p) (fun x => IHp _) elements) as [H|H].
    + left; intros x; apply (proj1 (Forall_forall _ _) H), elements_cover.
    + right; intros Hs; apply H, Forall_forall; intros; apply Hs.
Defined.

Lemma den_and rho p q : sat rho (And p q) <-> sat rho p /\ sat rho q.
Proof. destruct (sat_dec p rho), (sat_dec q rho); cbn [And hs_formula_denote]; tauto. Qed.
Lemma den_or rho p q : sat rho (Or p q) <-> sat rho p \/ sat rho q.
Proof. destruct (sat_dec p rho); cbn [Or hs_formula_denote]; tauto. Qed.
Lemma den_iff rho p q : sat rho (Iff p q) <-> (sat rho p <-> sat rho q).
Proof. unfold Iff; rewrite den_and; reflexivity. Qed.
Lemma den_ex rho p : sat rho (Ex p) <-> exists x, sat (extend x rho) p.
Proof.
  split; [|intros [x H] N; exact (N x H)].
  intros N. destruct (Exists_dec (fun x => sat (extend x rho) p) elements (fun x => sat_dec p _)) as [H|H].
  - apply Exists_exists in H as [x [_ H]]; now exists x.
  - exfalso; apply N; intros x Hx; apply H, Exists_exists; exists x; auto using elements_cover.
Qed.

Lemma lift_value rho x t : tm (extend x rho) (ren_term S t) = tm rho t.
Proof. rewrite hs_term_denote_ren; reflexivity. Qed.

Lemma den_subset rho a b : sat rho (Theories.subset a b) <->
  FiniteCodes.subset (val (tm rho a)) (val (tm rho b)).
Proof.
  change ((forall z, inc z (tm (extend z rho) (ren_term S a)) ->
                     inc z (tm (extend z rho) (ren_term S b))) <-> FiniteCodes.subset (val (tm rho a)) (val (tm rho b))).
  setoid_rewrite lift_value. split.
  - intros H i Hi. specialize (H (box i)); unfold inc in H.
    rewrite unbox in H by (pose proof (member_smaller _ _ Hi); pose proof (bound (tm rho a)); lia).
    now apply H.
  - intros H z; apply H.
Qed.

Lemma valid_hierarchy rho a b : sat rho (hierarchy_formula a b).
Proof.
  unfold hierarchy_formula; apply den_iff. rewrite den_ex.
  split.
  - intro Hb. apply (proj1 (hull_law _ _ _ (bound (tm rho a)))) in Hb as [i [Hi Hs]].
    assert (Hrange : i < size) by (pose proof (member_smaller _ _ Hi); pose proof (bound (tm rho a)); lia).
    exists (box i); apply den_and; split.
    + change (member (val (box i)) (val (tm (extend (box i) rho) (ren_term S a)))).
      now rewrite unbox, lift_value.
    + apply den_subset; change (FiniteCodes.subset (val (tm (extend (box i) rho) (ren_term S b)))
        (hull (S k) (val (box i)))). now rewrite unbox, lift_value.
  - intros [z Hz]; apply den_and in Hz as [Hz Hs]. apply den_subset in Hs.
    apply (proj2 (hull_law _ _ _ (bound (tm rho a)))).
    exists (val z); split.
    + change (inc z (tm (extend z rho) (ren_term S a))) in Hz. now rewrite lift_value in Hz.
    + change (FiniteCodes.subset (val (tm (extend z rho) (ren_term S b))) (hull (S k) (val z))) in Hs.
      now rewrite lift_value in Hs.
Qed.

Lemma valid_extensionality rho a b : sat rho (extensionality_formula a b).
Proof.
  unfold extensionality_formula; apply den_iff; split.
  - intros E z; apply den_iff; change (inc z (tm (extend z rho) (ren_term S a)) <->
    inc z (tm (extend z rho) (ren_term S b))); rewrite !lift_value; now rewrite (E : tm rho a = tm rho b).
  - intro H. apply ext, Nat.bits_inj; intro i.
    destruct (lt_dec i size) as [Hi|Hi].
    + pose proof (proj1 (den_iff (extend (box i) rho) (mem (Var 0) (ren_term S a)) (mem (Var 0) (ren_term S b))) (H (box i))) as Hz.
      change (inc (box i) (tm (extend (box i) rho) (ren_term S a)) <->
              inc (box i) (tm (extend (box i) rho) (ren_term S b))) in Hz.
      unfold inc, member in Hz. rewrite !lift_value, unbox in Hz by exact Hi.
      destruct (Nat.testbit (val (tm rho a)) i), (Nat.testbit (val (tm rho b)) i); intuition congruence.
    + assert (outside : forall x : element, Nat.testbit (val x) i = false).
      { intro x; destruct (Nat.testbit (val x) i) eqn:E; [|reflexivity].
        pose proof (member_smaller _ _ E); pose proof (bound x); lia. }
      now rewrite !outside.
Qed.

Definition select_bits (a : element) (f : element -> bool) :=
  mask (fun i => Nat.testbit (val a) i && f (box i)) size.

Lemma selection_spec a f i :
  member i (select_bits a f) <-> member i (val a) /\ f (box i) = true.
Proof.
  unfold select_bits; rewrite mask_spec, andb_true_iff.
  pose proof (bound a) as Ha; unfold member; split; [tauto|].
  intros [H F]; pose proof (member_smaller _ _ H); split; [lia|auto].
Qed.

Lemma selection_bound a f : select_bits a f < size.
Proof.
  eapply Nat.le_lt_trans; [apply subset_le with (b := val a)|apply bound].
  intros i Hi; now apply selection_spec in Hi as [Hi _].
Qed.

Lemma valid_separation rho a p : sat rho (separation_formula a p).
Proof.
  pose (f := fun x => if sat_dec p (extend x rho) then true else false).
  pose (b := exist _ (select_bits (tm rho a) f) (selection_bound _ _) : element).
  unfold separation_formula; apply den_ex; exists b; intro z.
  apply den_iff; rewrite den_and.
  change (member (val z) (select_bits (tm rho a) f) <->
    inc z (tm (extend z (extend b rho)) (ren_term (fun i => S (S i)) a)) /\
    sat (extend z (extend b rho)) (ren (up_ren S) p)).
  rewrite selection_spec, hs_term_denote_ren, hs_formula_denote_ren.
  assert (E : sat (fun i => extend z (extend b rho) (up_ren S i)) p <-> sat (extend z rho) p).
  { apply hs_formula_denote_ext; intros [|i]; reflexivity. }
  rewrite E. replace (box (val z)) with z by (symmetry; apply ext, unbox, bound).
  unfold f, inc; destruct (sat_dec p (extend z rho)); intuition congruence.
Qed.

Definition ordinal_element n (H : n <= k) : element :=
  exist _ (ordinal n) (Nat.lt_le_trans _ _ _ (ordinal_bound n)
    (tower_mono _ _ (proj1 (Nat.succ_le_mono _ _) H))).

Lemma numeral_witness n : forall H : n <= k, forall rho,
  sat (extend (ordinal_element n H) rho) (numeral n).
Proof.
  induction n as [|n IH]; intros H rho.
  - cbn [numeral empty]; intros z Hz. change (member (val z) 0) in Hz.
    unfold member in Hz; rewrite Nat.bits_0 in Hz; discriminate.
  - assert (Hn : n <= k) by lia. cbn [numeral]. apply den_ex.
    exists (ordinal_element n Hn); apply den_and; split; [apply IH|].
    intro z; apply den_iff; rewrite den_or.
    change (member (val z) (ordinal (S n)) <->
      z = ordinal_element n Hn \/ member (val z) (ordinal n)).
    rewrite ordinal_succ. split; intros [He|Hz]; auto.
    + left; now apply ext.
    + subst; auto.
Qed.

Definition tag_height (tag : axiom_tag) := match tag with HNumeral n => n | _ => 0 end.

Lemma raw_valid tag p : tag_height tag <= k ->
  raw_axiom THFinite tag = Some p -> forall rho, sat rho p.
Proof.
  intros Hk Hp rho.
  destruct tag; cbn [raw_axiom is_ea is_h is_hfinite guard andb] in Hp; try discriminate;
    inversion Hp; subst p.
  - cbn [hs_formula_denote]; tauto.
  - cbn [hs_formula_denote]; tauto.
  - cbn [hs_formula_denote]; destruct (sat_dec p0 rho); tauto.
  - intros H P x; exact (H x (P x)).
  - intros H x.
    apply (proj2 (hs_formula_denote_ren model _ S _)); exact H.
  - intro H; unfold subst0; apply (proj2 (hs_formula_denote_subst model _ _ _)).
    apply (proj2 (hs_formula_denote_ext model (fun i => tm rho (single t i)) (extend (tm rho t) rho) p0 ltac:(intros [|i]; reflexivity))); apply H.
  - reflexivity.
  - cbn [hs_formula_denote hs_equality]; congruence.
  - destruct f; cbn [hs_formula_denote hs_term_denote hs_equality]; congruence.
  - cbn [hs_formula_denote hs_term_denote hs_equality]; congruence.
  - intros E; apply den_iff; cbn; tauto.
  - intros E F; apply den_iff; cbn [hs_formula_denote]; now rewrite
      (E : tm rho a = tm rho b), (F : tm rho c = tm rho d).
  - intros E F G; apply den_iff; cbn; tauto.
  - apply valid_extensionality.
  - apply valid_separation.
  - apply valid_hierarchy.
  - apply den_ex. exists (ordinal_element index Hk); apply numeral_witness.
Qed.
Lemma accepted_raw T tag p : axiom_formula T tag = Some p -> raw_axiom T tag = Some p.
Proof.
  unfold axiom_formula; destruct (raw_axiom T tag); [|discriminate].
  intro H; apply guard_some in H as [_ ->]; reflexivity.
Qed.

Theorem axiom_valid tag p : tag_height tag <= k ->
  axiom_formula THFinite tag = Some p -> forall rho, sat rho p.
Proof. intros Hk Hp; apply (raw_valid tag); [exact Hk|now apply accepted_raw]. Qed.

Theorem base_model : hs_model model.
Proof.
  intros tag p H; apply accepted_raw in H; apply (raw_valid tag).
  - destruct tag; cbn [tag_height]; try apply Nat.le_0_l; discriminate.
  - destruct tag; exact H || discriminate.
Qed.
End Level.

Definition fragment_height := fold_right (fun a n => Nat.max (tag_height a) n) 0.
Lemma height_member tags tag : In tag tags -> tag_height tag <= fragment_height tags.
Proof.
  induction tags; cbn [In fragment_height fold_right]; [tauto|].
  intros [<-|H]; [apply Nat.le_max_l|eapply Nat.le_trans; [apply IHtags, H|apply Nat.le_max_r]].
Qed.

Theorem finite_tag_model tags :
  exists (M : h_setoid_structure) (xs : list (hs_carrier M)),
    hs_model M /\ NoDup xs /\ (forall x, In x xs) /\ length xs = tower (S (fragment_height tags)) /\
    forall tag, In tag tags -> forall p, axiom_formula THFinite tag = Some p ->
    forall rho, hs_formula_denote M rho p.
Proof.
  exists (model (fragment_height tags)), (elements (fragment_height tags)).
  repeat split.
  - apply base_model.
  - apply elements_nodup.
  - exact (elements_cover _).
  - unfold elements; now rewrite length_map, length_seq.
  - intros; eapply axiom_valid; eauto using height_member.
Qed.

Definition accepted (p : formula) := exists tag, axiom_formula THFinite tag = Some p.
Theorem locally_finitely_satisfiable ps : Forall accepted ps ->
  exists (M : h_setoid_structure) (xs : list (hs_carrier M)),
    hs_model M /\ NoDup xs /\ (forall x, In x xs) /\
    forall p, In p ps -> forall rho, hs_formula_denote M rho p.
Proof.
  intro H.
  assert (HT : exists tags, forall p, In p ps ->
    exists tag, In tag tags /\ axiom_formula THFinite tag = Some p).
  { induction H as [|p ps [tag Hp] _ [tags IH]].
    - exists nil; intros q Hq; inversion Hq.
    - exists (tag :: tags); intros q [<-|Hq]; [exists tag; cbn; auto|].
      destruct (IH _ Hq) as [a [Ha Hax]]; exists a; cbn; auto. }
  destruct HT as [tags HT].
  destruct (finite_tag_model tags) as [M [xs [HM [ND [cover [_ good]]]]]].
  exists M,xs; repeat split; auto.
  intros p Hp; destruct (HT p Hp) as [tag [Hin E]]; eapply good; eauto.
Qed.

(** Generalization ranges over the same listed carrier. Combining two
    Hilbert proofs takes the larger of their numeral bounds. *)
Theorem theorem_height p : Provable THFinite p ->
  exists m, forall k, m <= k -> forall rho, hs_formula_denote (model k) rho p.
Proof.
  induction 1 as [tag p Hax|p q _ [m IHim] _ [n IHp]|p _ [m IHp]].
  - exists (tag_height tag); intros; eapply axiom_valid; eassumption.
  - exists (Nat.max m n); intros k Hk rho.
    apply (IHim k ltac:(lia) rho), IHp; lia.
  - exists m; intros k Hk rho x; apply IHp; exact Hk.
Qed.

Theorem finite_theorem_model ps : Forall (Provable THFinite) ps ->
  exists k, hs_model (model k) /\ NoDup (elements k) /\
    (forall x, In x (elements k)) /\
    forall p, In p ps -> forall rho, hs_formula_denote (model k) rho p.
Proof.
  intro H.
  assert (B : exists m, forall k, m <= k -> forall p, In p ps ->
    forall rho, hs_formula_denote (model k) rho p).
  { induction H as [|p ps Hp Hps [m IH]].
    - exists 0; intros k Hk p Hin; inversion Hin.
    - destruct (theorem_height p Hp) as [n Hn].
      exists (Nat.max n m); intros k Hk q [<-|Hin];
        [apply Hn; lia|eapply IH; [lia|exact Hin]]. }
  destruct B as [k Hk]; exists k; repeat split.
  - apply base_model.
  - apply elements_nodup.
  - apply elements_cover.
  - apply Hk; lia.
Qed.

Print Assumptions elements_cover.
Print Assumptions elements_nodup.
Print Assumptions valid_hierarchy.
Print Assumptions valid_separation.
Print Assumptions numeral_witness.
Print Assumptions base_model.
Print Assumptions axiom_valid.
Print Assumptions finite_tag_model.
Print Assumptions locally_finitely_satisfiable.
Print Assumptions theorem_height.
Print Assumptions finite_theorem_model.
