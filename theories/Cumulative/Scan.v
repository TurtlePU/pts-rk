(** The original scan and automatic normalizer, with their original
    budgets, work unchanged on the largest calculus. *)
From Stdlib Require Import PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import
  Rank Bounds Literals SortBounds AutomaticBound Normalization.
From PTSrk.Cumulative Require Import Rounds.
Import RankEstimate.
Local Existing Instance Full.cumulative.
Local Existing Instance Full.cumulative_total.

Definition small {n} (G : Ctx nat n) t L :=
  exists T, Full.extended G t T /\ maxRankLiteral T <= L.

Lemma small_sort {n} (G : Ctx nat n) t a L :
  wf G -> Full.extended G t (𝓤 a) -> small G t L ->
  exists k, Full.extended G t (𝓤 k) /\ k <= L.
Proof.
  intros w ha [T [h le]].
  destruct (expose_sort G t a T w ha h) as [k p].
  destruct (type_is_correct _ _ h w) as [r hr].
  exists k. split; [exact (proj1 (retarget G t T _ r w h hr p)) |].
  exact (Nat.le_trans _ _ _ (reachable_sort_literal _ _ p) le).
Qed.

(** At application inspect a reduct of a small operator classifier.
    Conversion on its own has no bound on the literals it may insert. *)
Lemma small_classifier {n} (t : Term nat n) : forall G T L,
  wf G -> ContextLiterals G L -> maxRankLiteral t <= L ->
  Full.extended G t T -> small G t (L + nodes t).
Proof.
  induction t; intros G T L w ctx raw h; cbn [maxRankLiteral nodes] in *.
  - exists (𝓤 0). split; [apply typ_𝓤; exact I | apply Nat.le_0_l].
  - destruct (Π_inversion Full.cumulative _ _ _ h) as [a [b [c [_ [ha [hb _]]]]]].
    pose proof (wf_cons a w ha) as wa.
    destruct (small_sort G t1 a _ w ha (IHt1 G _ L w ctx ltac:(lia) ha)) as [x [hx lx]].
    destruct (small_sort _ t2 b _ wa hb
      (IHt2 _ _ L wa ltac:(split; [exact ctx |lia]) ltac:(lia) hb)) as [y [hy ly]].
    exists (𝓤 (Nat.max (S x) y)). split.
    + exact (typ_Π x y _ hx hy (Nat.le_refl _)).
    + cbn [maxRankLiteral]. lia.
  - exists (G !! f). split; [apply typ_var |].
    pose proof (index_literal_bound G L ctx f). lia.
  - destruct (λ_inversion Full.cumulative _ _ _ h) as [a [B [ha [hb _]]]].
    destruct (IHt2 _ B L (wf_cons a w ha) ltac:(split; [exact ctx |lia]) ltac:(lia) hb)
      as [V [hv le]].
    exists (Π t1 V). split; [exact (typ_λ a ha hv) | cbn [maxRankLiteral]; lia].
  - destruct (app_inversion Full.cumulative _ _ _ h) as [A [B [hf [hu _]]]].
    destruct (IHt1 G _ L w ctx ltac:(lia) hf) as [V [hv le]].
    destruct (expose G t1 A B V w hf hv) as [C [D [p same]]].
    destruct (type_is_correct _ _ hv w) as [r hr].
    destruct (retarget G t1 V _ r w hv hr p) as [op formed].
    destruct (Π_inversion Full.cumulative _ _ _ formed) as [? [? [? [_ [hc _]]]]].
    exists (D ◁ t2). split.
    + eapply typ_app; [exact op |]. eapply typ_conv; eassumption.
    + pose proof (literal_reduction _ _ p) as lit. cbn [maxRankLiteral] in lit.
      pose proof (literal_subst D t2). lia.
Qed.

Lemma small_degree {n} (t : Term nat n) : forall G T L N,
  wf G -> ContextLiterals G L -> ContextNodes G N ->
  maxRankLiteral t <= L -> nodes t <= N -> Full.extended G t T ->
  degree G t (S (L+N)).
Proof.
  induction t; intros G T L N w ctx size raw len h; cbn [maxRankLiteral nodes] in *.
  - exists (𝓤 0), 0. split; [lia |]. split; apply typ_𝓤; exact I.
  - destruct (Π_inversion Full.cumulative _ _ _ h) as [a [b [c [rule [ha [hb _]]]]]].
    exists (𝓤 c), 0. split; [lia |]. split; [exact (typ_Π a b c ha hb rule) |].
    apply typ_𝓤; exact I.
  - pose proof (@typ_var nat Full.cumulative _ G f) as hv.
    destruct (type_is_correct _ _ hv w) as [r hr].
    destruct (small_sort G _ r _ w hr (small_classifier _ G _ L w ctx
      (index_literal_bound G L ctx f) hr)) as [k [hk le]].
    pose proof (index_nodes_bound G N size f).
    exists (G !! f), k. split; [lia | auto].
  - destruct (λ_inversion Full.cumulative _ _ _ h) as [a [B [ha [hb _]]]].
    destruct (small_sort G _ a _ w ha (small_classifier t1 G _ L w ctx ltac:(lia) ha))
      as [k [hk le]].
    destruct (IHt2 _ _ L N (wf_cons a w ha) ltac:(split; [exact ctx |lia]) ltac:(split; [exact size |lia])
      ltac:(lia) ltac:(lia) hb) as [V [l [bd [hv hV]]]].
    exists (Π t1 V), (Nat.max (S k) l). split; [lia |].
    split; [exact (typ_λ k hk hv) | exact (typ_Π k l _ hk hV (Nat.le_refl _))].
  - destruct (app_inversion Full.cumulative _ _ _ h) as [A [B [hf _]]].
    exact (proj2 (application_degree _ _ _ _ _ w h
      (IHt1 _ _ L N w ctx size ltac:(lia) ltac:(lia) hf))).
Qed.

Theorem scan {n} (t : Term nat n) : forall G T L N,
  wf G -> ContextLiterals G L -> ContextNodes G N ->
  maxRankLiteral t <= L -> nodes t <= N -> Full.extended G t T ->
  bounded G t (S (L+N)).
Proof.
  induction t; intros G T L N w ctx size raw len h; cbn [maxRankLiteral nodes bounded] in *;
    try exact I.
  - destruct (Π_inversion Full.cumulative _ _ _ h) as [a [b [c [_ [ha [hb _]]]]]].
    split; [eapply IHt1; try eassumption; lia |].
    exact (IHt2 _ _ L N (wf_cons a w ha) ltac:(split; [exact ctx |lia]) ltac:(split; [exact size |lia])
      ltac:(lia) ltac:(lia) hb).
  - destruct (λ_inversion Full.cumulative _ _ _ h) as [a [B [ha [hb _]]]].
    split; [eapply IHt1; try eassumption; lia |].
    exact (IHt2 _ _ L N (wf_cons a w ha) ltac:(split; [exact ctx |lia]) ltac:(split; [exact size |lia])
      ltac:(lia) ltac:(lia) hb).
  - destruct (app_inversion Full.cumulative _ _ _ h) as [A [B [hf [hu _]]]].
    split; [eapply IHt1; try eassumption; lia |].
    split; [eapply IHt2; try eassumption; lia |].
    intro. eapply small_degree; [exact w |exact ctx |exact size |lia |lia |exact hf].
Qed.

Theorem automatic (t T : Term nat 0) : Full.extended ε t T ->
  exists u, fst (automaticNormalizer t) = Some u /\ t ↠ᵝ u /\
    (forall v, ~ u →ᵝ v) /\ Full.extended ε u T /\
    snd (automaticNormalizer t) <= tower (4*encodingSize t+3) (18*encodingSize t+8).
Proof.
  intro h.
  destruct (fixed_degree (conservativeRank t) ε t T wf_empty h
    (scan t _ _ _ _ wf_empty I I (Nat.le_refl _) (Nat.le_refl _) h))
    as [u [out [path [nf [typed _]]]]].
  exists u. rewrite automaticNormalizer_projection.
  exact (conj out (conj path (conj nf (conj typed (automaticNormalizer_cost t))))).
Qed.

Print Assumptions small_classifier.
Print Assumptions scan.
Print Assumptions automatic.
