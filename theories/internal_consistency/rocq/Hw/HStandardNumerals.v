(** Standard finite ordinal witnesses in arbitrary H models.
    Induction in this file is on an external fixed natural number. It does
    not supply induction on arbitrary predicates of the H carrier. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories HInterpretation HSetSemantics HSetoidSemantics
  HSetoidFacts HSetoidRankCore HSetoidCoreModel HSetoidCardinalSets
  HNativeLaws.
Unset Implicit Arguments.

Fixpoint hsn_numeral (M : h_setoid_structure) (n : nat) (x : hs_carrier M) : Prop :=
  match n with
  | 0 => hss_empty M x
  | S k => exists y, hsn_numeral M k y /\ hss_successor M y x
  end.

Fixpoint hsn_numeral_template n : formula :=
  match n with
  | 0 => empty (Var 0)
  | S k => Ex (And (hsn_numeral_template k) (successor (Var 0) (Var 1)))
  end.

Theorem hsn_numeral_template_language n : formula_wf TH (hsn_numeral_template n) = true.
Proof. induction n; [reflexivity|]. cbn [hsn_numeral_template Ex And formula_wf]. now rewrite IHn. Qed.

Theorem hsn_numeral_template_scoped n : scoped 1 (hsn_numeral_template n) = true.
Proof.
  induction n; [reflexivity|].
  change (scoped 2 (hsn_numeral_template n) && true = true).
  rewrite andb_true_r. eapply scoped_mono with (n := 1); [lia|exact IHn].
Qed.

Theorem hsn_numeral_template_denote M (classic : h_classical) n rho :
  hs_formula_denote M rho (hsn_numeral_template n) <-> hsn_numeral M n (rho 0).
Proof.
  revert rho. induction n; intro rho; cbn [hsn_numeral_template hsn_numeral].
  - apply hss_empty_denote.
  - rewrite (hss_denote_ex M classic).
    setoid_rewrite (hss_denote_and M classic).
    setoid_rewrite IHn. setoid_rewrite (hss_successor_denote M classic).
    cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hsn_no_self M (classic : h_classical) (HM : hs_model M) a : ~ hs_membership M a a.
Proof.
  intro Haa.
  destruct (hs_model_separation M classic HM a (fun _ => a) (Eq (Var 0) (Var 1)) eq_refl)
    as [s Hs].
  assert (Has : hs_membership M a s).
  { apply (proj2 (Hs a)). split; [exact Haa|apply hs_model_reflexive, HM]. }
  destruct (hss_model_regularity M classic (hn_regularity_laws classic) HM s (ex_intro _ a Has))
    as [y [Hys Hminimal]].
  destruct (proj1 (Hs y) Hys) as [Hya Eya].
  change (hs_equality M y a) in Eya.
  apply (Hminimal y); [|exact Hys].
  exact (proj2 (hs_model_membership_congruent M classic HM y a y a Eya Eya) Haa).
Qed.

Theorem hsn_empty_exists M (classic : h_classical) (HM : hs_model M) :
  exists e, hss_empty M e.
Proof.
  destruct (hs_model_separation M classic HM (hs_default M) (fun _ => hs_default M)
    (Not (Eq (Var 0) (Var 0))) eq_refl) as [e He].
  exists e. intros z Hz. destruct (proj1 (He z) Hz) as [_ Hnot].
  exact (Hnot (hs_model_reflexive M HM z)).
Qed.

Theorem hsn_empty_natural M (classic : h_classical) (HM : hs_model M) e :
  hss_empty M e -> hss_nat M e.
Proof.
  intro He. split.
  - split; [intros z Hz; exfalso; exact (He z Hz)|].
    intros z Hz. exfalso. exact (He z Hz).
  - intros z [Hz|Ez]; [exfalso; exact (He z Hz)|]. right. intros w Hw.
    apply (He w). exact (proj1 (hs_model_membership_congruent M classic HM
      w w z e (hs_model_reflexive M HM w) Ez) Hw).
Qed.

Theorem hsn_successor_proper M (classic : h_classical) (HM : hs_model M) a a' b b' :
  hs_equality M a a' -> hs_equality M b b' -> hss_successor M a b -> hss_successor M a' b'.
Proof.
  intros Ea Eb H z.
  rewrite <- (hs_model_membership_congruent M classic HM z z b b'
    (hs_model_reflexive M HM z) Eb).
  rewrite (H z).
  rewrite (hs_model_equality_congruent M HM z z a a'
    (hs_model_reflexive M HM z) Ea).
  rewrite (hs_model_membership_congruent M classic HM z z a a'
    (hs_model_reflexive M HM z) Ea). reflexivity.
Qed.

Theorem hsn_numeral_proper M (classic : h_classical) (HM : hs_model M) n a b :
  hs_equality M a b -> hsn_numeral M n a -> hsn_numeral M n b.
Proof.
  intros E H. destruct n; cbn [hsn_numeral] in *.
  - intros z Hz. apply (H z).
    exact (proj2 (hs_model_membership_congruent M classic HM z z a b
      (hs_model_reflexive M HM z) E) Hz).
  - destruct H as [y [Hy Hya]]. exists y. split; [exact Hy|].
    exact (hsn_successor_proper M classic HM y y a b (hs_model_reflexive M HM y) E Hya).
Qed.

Theorem hsn_numeral_natural M (classic : h_classical) (HM : hs_model M) n a :
  hsn_numeral M n a -> hss_nat M a.
Proof.
  revert a. induction n; intros a Ha; cbn [hsn_numeral] in Ha.
  - exact (hsn_empty_natural M classic HM a Ha).
  - destruct Ha as [b [Hb Hba]]. exact (hss_nat_successor M classic HM b a (IHn b Hb) Hba).
Qed.

Theorem hsn_numeral_unique M (classic : h_classical) (HM : hs_model M) n a b :
  hsn_numeral M n a -> hsn_numeral M n b -> hs_equality M a b.
Proof.
  revert a b. induction n; intros a b Ha Hb.
  - apply (proj2 (hs_model_extensionality M classic HM a b)).
    intro z. split; intro Hz; exfalso; [exact (Ha z Hz)|exact (Hb z Hz)].
  - destruct Ha as [x [Hx Hxa]], Hb as [y [Hy Hyb]].
    apply (hss_successor_unique M classic HM y a b); [|exact Hyb].
    exact (hsn_successor_proper M classic HM x y a a (IHn x y Hx Hy)
      (hs_model_reflexive M HM a) Hxa).
Qed.

Theorem hsn_ordinal_successor_injective M (classic : h_classical) (HM : hs_model M) a b c :
  hss_ordinal M a -> hss_ordinal M b ->
  hss_successor M a c -> hss_successor M b c -> hs_equality M a b.
Proof.
  intros [Hat _] [Hbt _] Hac Hbc.
  destruct (proj1 (Hbc a) (hss_successor_member M HM a c Hac)) as [E|Hab]; [exact E|].
  destruct (proj1 (Hac b) (hss_successor_member M HM b c Hbc)) as [E|Hba].
  - exact (hs_model_symmetric M HM b a E).
  - exfalso. exact (hsn_no_self M classic HM a (Hat b Hba a Hab)).
Qed.

Theorem hsn_numeral_index_unique M (classic : h_classical) (HM : hs_model M) n m a :
  hsn_numeral M n a -> hsn_numeral M m a -> n = m.
Proof.
  revert m a. induction n; intros m a Ha Hm; destruct m.
  - reflexivity.
  - destruct Hm as [b [Hb Hba]]. exfalso. exact (Ha b (hss_successor_member M HM b a Hba)).
  - destruct Ha as [b [Hb Hba]]. exfalso. exact (Hm b (hss_successor_member M HM b a Hba)).
  - destruct Ha as [b [Hb Hba]], Hm as [c [Hc Hca]].
    assert (Ebc : hs_equality M b c).
    { apply (hsn_ordinal_successor_injective M classic HM b c a).
      - exact (proj1 (hsn_numeral_natural M classic HM n b Hb)).
      - exact (proj1 (hsn_numeral_natural M classic HM m c Hc)).
      - exact Hba.
      - exact Hca. }
    f_equal. apply (IHn m b Hb).
    exact (hsn_numeral_proper M classic HM m c b (hs_model_symmetric M HM b c Ebc) Hc).
Qed.

Theorem hsn_numeral_member M (classic : h_classical) (HM : hs_model M) n a x :
  hsn_numeral M n a -> hs_membership M x a ->
  exists j, j < n /\ hsn_numeral M j x.
Proof.
  revert a x. induction n; intros a x Ha Hxa.
  - exfalso. exact (Ha x Hxa).
  - destruct Ha as [b [Hb Hba]]. apply Hba in Hxa as [E|Hxb].
    + exists n. split; [lia|].
      exact (hsn_numeral_proper M classic HM n b x (hs_model_symmetric M HM x b E) Hb).
    + destruct (IHn b x Hb Hxb) as [j [Hj Hx]]. exists j. split; [lia|exact Hx].
Qed.

Theorem hsn_numeral_below_exists M (classic : h_classical) (HM : hs_model M) n a :
  hsn_numeral M n a -> forall j, j <= n ->
  exists x, hsn_numeral M j x /\ (hs_membership M x a \/ hs_equality M x a).
Proof.
  revert a. induction n; intros a Ha j Hj.
  - assert (j = 0) by lia. subst j. exists a. split; [exact Ha|right; apply hs_model_reflexive, HM].
  - destruct (Nat.eq_dec j (S n)) as [->|Hneq].
    + exists a. split; [exact Ha|right; apply hs_model_reflexive, HM].
    + destruct Ha as [b [Hb Hba]].
      destruct (IHn b Hb j ltac:(lia)) as [x [Hx [Hxb|Exb]]]; exists x; split; try exact Hx;
        left; apply Hba; [right; exact Hxb|left; exact Exb].
Qed.

Theorem hsn_numeral_member_iff M (classic : h_classical) (HM : hs_model M) n m a b :
  hsn_numeral M n a -> hsn_numeral M m b ->
  (hs_membership M a b <-> n < m).
Proof.
  intros Ha Hb. split.
  - intro Hab. destruct (hsn_numeral_member M classic HM m b a Hb Hab) as [j [Hj Hja]].
    rewrite (hsn_numeral_index_unique M classic HM n j a Ha Hja). exact Hj.
  - intro Hnm.
    destruct (hsn_numeral_below_exists M classic HM m b Hb n ltac:(lia)) as [x [Hx [Hxb|Exb]]].
    + exact (proj2 (hs_model_membership_congruent M classic HM a x b b
        (hsn_numeral_unique M classic HM n a x Ha Hx) (hs_model_reflexive M HM b)) Hxb).
    + exfalso. pose proof (hsn_numeral_proper M classic HM n x b Exb Hx) as Hnb.
      pose proof (hsn_numeral_index_unique M classic HM n m b Hnb Hb). lia.
Qed.

Theorem hsn_numeral_equality_iff M (classic : h_classical) (HM : hs_model M) n m a b :
  hsn_numeral M n a -> hsn_numeral M m b ->
  (hs_equality M a b <-> n = m).
Proof.
  intros Ha Hb. split.
  - intro E. exact (hsn_numeral_index_unique M classic HM n m b
      (hsn_numeral_proper M classic HM n a b E Ha) Hb).
  - intros ->. exact (hsn_numeral_unique M classic HM m a b Ha Hb).
Qed.

Theorem hsn_missing_numeral_bound M (classic : h_classical) (HM : hs_model M) k :
  (~ exists a, hsn_numeral M k a) ->
  forall x, hss_nat M x -> exists j, j < k /\ hsn_numeral M j x.
Proof.
  induction k; intros Hmissing x Hx.
  - exfalso. apply Hmissing. apply (hsn_empty_exists M classic HM).
  - assert (Hcase : (exists a, hsn_numeral M k a) \/ ~ exists a, hsn_numeral M k a).
    { apply classic. tauto. }
    destruct Hcase as [[a Ha]|Hnone].
    + destruct (hss_ordinal_trichotomy M classic (hn_ordinal_trichotomy_laws classic) HM x a
        (proj1 Hx) (proj1 (hsn_numeral_natural M classic HM k a Ha))) as [Hxa|[Exa|Hax]].
      * destruct (hsn_numeral_member M classic HM k a x Ha Hxa) as [j [Hj Hjx]].
        exists j. split; [lia|exact Hjx].
      * exists k. split; [lia|]. exact (hsn_numeral_proper M classic HM k a x
          (hs_model_symmetric M HM x a Exa) Ha).
      * exfalso. destruct (hss_successor_exists M classic (hn_rank_core_laws classic) HM a x Hax)
          as [b Hab]. apply Hmissing. exists b, a. auto.
    + destruct (IHk Hnone x Hx) as [j [Hj Hjx]]. exists j. split; [lia|exact Hjx].
Qed.

Theorem hsn_numeral_successor_iff M (classic : h_classical) (HM : hs_model M) n a b :
  hsn_numeral M n a -> (hss_successor M a b <-> hsn_numeral M (S n) b).
Proof.
  intro Ha. split.
  - intro Hab. exists a. auto.
  - intros [c [Hc Hcb]].
    exact (hsn_successor_proper M classic HM c a b b
      (hsn_numeral_unique M classic HM n c a Hc Ha) (hs_model_reflexive M HM b) Hcb).
Qed.

Theorem hsn_numeral_empty_iff M (classic : h_classical) (HM : hs_model M) n a :
  hsn_numeral M n a -> (hss_empty M a <-> n = 0).
Proof.
  intro Ha. split.
  - intro Hempty. exact (hsn_numeral_index_unique M classic HM n 0 a Ha Hempty).
  - intros ->. exact Ha.
Qed.

Theorem hsn_numeral_order_iff M (classic : h_classical) (HM : hs_model M) n m a b :
  hsn_numeral M n a -> hsn_numeral M m b ->
  ((hs_membership M a b \/ hs_equality M a b) <-> n <= m).
Proof.
  intros Ha Hb. rewrite (hsn_numeral_member_iff M classic HM n m a b Ha Hb),
    (hsn_numeral_equality_iff M classic HM n m a b Ha Hb). lia.
Qed.

Theorem hsn_numeral_below M (classic : h_classical) (HM : hs_model M) n b x :
  hsn_numeral M n b -> (hs_membership M x b \/ hs_equality M x b) ->
  exists j, j <= n /\ hsn_numeral M j x.
Proof.
  intros Hb [Hxb|Exb].
  - destruct (hsn_numeral_member M classic HM n b x Hb Hxb) as [j [Hj Hx]].
    exists j. split; [lia|exact Hx].
  - exists n. split; [lia|]. exact (hsn_numeral_proper M classic HM n b x
      (hs_model_symmetric M HM x b Exb) Hb).
Qed.

Print Assumptions hsn_numeral_template_denote.
Print Assumptions hsn_numeral_index_unique.
Print Assumptions hsn_numeral_member_iff.
Print Assumptions hsn_numeral_below_exists.
Print Assumptions hsn_missing_numeral_bound.
