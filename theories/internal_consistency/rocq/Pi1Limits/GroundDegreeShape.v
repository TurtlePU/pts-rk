(** Refines SortBounds.sort_rank_size by using the asymmetric product rule.
    Copied occurrences and right-nested domains can have independent sizes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Inversions Preservation Ranks
  Reduction DefEq AbstractRewriting Congruence.
From PTSrk.NormalizationComplexity Require Import Rank Bounds Literals Morphisms
 SortBounds RedexRanks AutomaticBound.
From Pi1Limits Require Import GroundDegree.
Import RankEstimate.

Fixpoint shape {n} (t:Term nat n) :=
 match t with
 | Π A B | lam A B => Nat.max (S(shape A)) (shape B)
 | app f u => Nat.max (shape f)(shape u)
 | _ => 0
 end.
Lemma shape_rename {n} (t:Term nat n) : forall m (f:Fin n->Fin m),
 shape(rename f t)=shape t.
Proof. induction t;intros;cbn [rename shape];f_equal;auto. Qed.
Theorem sort_rank_shape {m} (t : Term nat m) : forall G n D (sigma : Fin m -> Term nat n) args r d,
  ContextLiterals G d -> maxRankLiteral t <= d ->
  (forall i, maxRankLiteral (sigma i) <= d) ->
  @wf nat RankSorts n D -> TypedSub G D sigma ->
  Forall (fun u => maxRankLiteral u <= d) args ->
  @typ nat RankSorts n D (apps (replace sigma t) args) (𝓤 r) ->
  r <= d + shape t.
Proof.
  induction t; intros G k D sigma args r d HGL HL HSL HD Hs Hargs Ht.
  - destruct args as [|u args].
    + cbn [apps replace] in Ht. destruct (𝓤_inversion RankSorts l (𝓤 r) Ht) as [q [Hq HE]].
      apply equiv_𝓤_inversion in HE. change (q = 0) in Hq. cbn [shape]. lia.
    + cbn [apps replace] in Ht.
      destruct (apps_typed_prefix D args _ _ Ht) as [C HC].
      destruct (app_inversion RankSorts (𝓤 l) u C HC) as [A [B [Hf [Hu HE]]]].
      destruct (𝓤_inversion RankSorts l (Π A B) Hf) as [q [Hq HF]].
      exfalso; eapply product_not_sort; exact HF.
  - destruct args as [|u args].
    + cbn [apps replace] in Ht.
      destruct (Π_inversion RankSorts (replace sigma t1) (𝓤 r) (replace (transpose sigma) t2) Ht)
        as [a [b [q [Hrule [HA [HB HE]]]]]].
      apply equiv_𝓤_inversion in HE. change (q = Nat.max (S a) b) in Hrule.
      cbn [maxRankLiteral] in HL. apply Nat.max_lub_iff in HL as [HLA HLB].
      assert (Hra : a <= d + shape t1).
      { eapply IHt1 with (args := nil); eauto. }
      assert (Hrb : b <= d + shape t2).
      { eapply IHt2 with (G := G & t1) (sigma := transpose sigma) (args := nil).
        - split; assumption.
        - exact HLB.
        - apply transpose_literal_bound; exact HSL.
        - eapply wf_cons; eassumption.
        - apply typed_sub_lift; exact Hs.
        - constructor.
        - exact HB. }
      cbn [shape]. lia.
    + cbn [apps replace] in Ht.
      destruct (apps_typed_prefix D args _ _ Ht) as [C HC].
      destruct (app_inversion RankSorts _ u C HC) as [A [B [Hf [Hu HE]]]].
      destruct (Π_inversion RankSorts _ (Π A B) _ Hf) as [a [b [q [Hrule [HA [HB HF]]]]]].
      exfalso; eapply product_not_sort; exact HF.
  - cbn [replace] in Ht.
    assert (HLI : maxRankLiteral (replace sigma (G !! f)) <= d).
    { apply literal_replace; [apply index_literal_bound; exact HGL | exact HSL]. }
    pose proof (spine_value_bound args D (sigma f) (replace sigma (G !! f)) r d
      HD (Hs f) Ht HLI Hargs) as HR.
    pose proof (value_literal_bound _ d HLI). cbn [shape]. lia.
  - destruct args as [|u args].
    + cbn [apps replace] in Ht.
      destruct (λ_inversion RankSorts _ (𝓤 r) _ Ht) as [a [B [HA [HB HE]]]].
      exfalso. eapply product_not_sort. symmetry; exact HE.
    + cbn [apps replace] in Ht.
      inversion Hargs as [|? ? HLu HLrest]; subst.
      destruct (apps_typed_prefix D args _ _ Ht) as [C HC].
      destruct (app_inversion RankSorts _ u C HC) as [U [V [Hf [Hu HE]]]].
      destruct (λ_inversion RankSorts _ (Π U V) _ Hf) as [a [B [HA [HB HF]]]].
      apply equiv_Π_inversion in HF as [HUA HVB].
      assert (HuA : @typ nat RankSorts k D u (replace sigma t1)).
      { eapply typ_conv; [exact Hu | exact HA | exact HUA]. }
      assert (Hbody : @typ nat RankSorts k D (apps (replace (fin_match u sigma) t2) args) (𝓤 r)).
      { rewrite <- replace_cons_subst.
        eapply subject_reduction'; [exact Ht | exact HD |].
        apply apps_reduction, rtc_in. constructor. }
      assert (HR : r <= d + shape t2).
      { eapply IHt2 with (G := G & t1) (sigma := fin_match u sigma) (args := args); try eassumption.
        - split; [exact HGL | cbn [maxRankLiteral] in HL; lia].
        - cbn [maxRankLiteral] in HL; lia.
        - intro i; dependent elimination i; cbn [fin_match]; auto.
        - apply typed_sub_cons; assumption. }
      cbn [shape]. lia.
  - cbn [replace] in Ht. cbn [maxRankLiteral] in HL.
    assert (HR : r <= d + shape t1).
    { eapply IHt1 with (args := List.cons (replace sigma t2) args); try eassumption; [lia |].
      constructor; [apply literal_replace; [lia | exact HSL] | exact Hargs]. }
    cbn [shape]. lia.
Qed.

Corollary typed_sort_shape {n} G (t : Term nat n) r d :
  @wf nat RankSorts n G -> ContextLiterals G d -> maxRankLiteral t <= d ->
  @typ nat RankSorts n G t (𝓤 r) -> r <= d + shape t.
Proof.
  intros HG HGL HL Ht.
  eapply sort_rank_shape with (sigma := fun i => var i) (args := nil); try eassumption.
  - intro i; cbn [maxRankLiteral]; lia.
  - intro i; rewrite replace_var; constructor.
  - constructor.
  - cbn [apps]; rewrite replace_var; exact Ht.
Qed.
Fixpoint ContextShape {n} (G : Ctx nat n) N : Prop :=
  match G with ε => True | D & A => ContextShape D N /\ shape A <= N end.
Lemma index_shape_bound {n} (G : Ctx nat n) N :
  ContextShape G N -> forall i, shape (G !! i) <= N.
Proof.
  induction G; intros H i; dependent elimination i; cbn [ContextShape] in H;
    cbn [index ctx_top ctx_pred fin_match]; unfold shift; rewrite shape_rename; intuition auto.
Qed.

Theorem type_rank_shape_bound {n} (t : Term nat n) : forall G r d N,
  @wf nat RankSorts n G -> ContextLiterals G d -> ContextShape G N ->
  maxRankLiteral t <= d -> shape t <= N -> TypeRank G t r -> r <= S (d+N).
Proof.
  induction t; intros G r d N HG HGL HGN HL HN HR;
    destruct HR as [T [Ht HT]].
  - destruct (𝓤_inversion RankSorts l T Ht) as [q [Hq HE]].
    assert (HQ : @typ nat RankSorts n G (𝓤 q) (𝓤 0)) by (constructor; reflexivity).
    pose proof (convertible_sort_rank G T (𝓤 q) r 0 HG HT HQ HE). lia.
  - destruct (Π_inversion RankSorts t1 T t2 Ht) as [a [b [q [Hrule [HA [HB HE]]]]]].
    assert (HQ : @typ nat RankSorts n G (𝓤 q) (𝓤 0)) by (constructor; reflexivity).
    pose proof (convertible_sort_rank G T (𝓤 q) r 0 HG HT HQ HE). lia.
  - pose proof (var_inversion RankSorts f T Ht) as HE.
    assert (Hv : @typ nat RankSorts n G (var f) (G !! f)) by constructor.
    destruct (type_is_correct _ _ Hv HG) as [q HQ].
    pose proof (convertible_sort_rank G T (G !! f) r q HG HT HQ HE) as Er.
    pose proof (typed_sort_shape G (G !! f) q d HG HGL (index_literal_bound G d HGL f) HQ).
    pose proof (index_shape_bound G N HGN f). lia.
  - destruct (λ_inversion RankSorts t1 T t2 Ht) as [a [B [HA [HB HE]]]].
    assert (HGA : @wf nat RankSorts (S n) (G & t1)) by (eapply wf_cons; eassumption).
    destruct (type_is_correct _ _ HB HGA) as [b HBsort].
    assert (HP : @typ nat RankSorts n G (Π t1 B) (𝓤 (Nat.max (S a) b))).
    { eapply typ_Π; try eassumption; reflexivity. }
    pose proof (convertible_sort_rank G T (Π t1 B) r (Nat.max (S a) b) HG HT HP HE) as Er.
    cbn [maxRankLiteral shape] in HL, HN.
    assert (Ha : a <= d + shape t1) by (eapply typed_sort_shape; eauto; lia).
    assert (Hb : b <= S (d+N)).
    { eapply IHt2; [exact HGA | split; [exact HGL | lia] | split; [exact HGN | lia] |
        lia | lia | exists B; auto]. }
    lia.
  - destruct (app_inversion RankSorts t1 t2 T Ht) as [U [V [Hf [Hu HE]]]].
    destruct (typing_type_rank G t1 (Π U V) HG Hf) as [q Hq].
    assert (Hrq : r <= q).
    { eapply application_rank_le_function; [exact HG | exists T; split; [exact Ht | exact HT] | exact Hq]. }
    assert (HqN : q <= S (d+N)).
    { eapply IHt1; try eassumption; cbn [shape maxRankLiteral] in *; lia. }
    lia.
Qed.

Lemma interior_shape n (t:Term nat n) : forall G T d N,
 @wf nat RankSorts n G -> ContextLiterals G d -> ContextShape G N ->
 maxRankLiteral t <= d -> shape t <= N -> @typ nat RankSorts n G t T -> inside G t (S(d+N)).
Proof.
 induction t as [n i|n A left B right|n i|n A left b right|n f left u right];
   intros G T d N wfG lit ctx literals size typed; cbn [inside]; try exact I.
 - destruct (Π_inversion RankSorts _ _ _ typed) as (a & b & c & rule & dom & cod & eq).
   split.
   + intros q atsort. pose proof (typed_sort_shape G _ _ d wfG lit literals atsort); lia.
   + cbn [maxRankLiteral shape] in literals,size.
     split; [eapply left; eauto; lia|eapply right; [eapply wf_cons; eassumption|
       split; [exact lit|lia]|split; [exact ctx|lia]|lia|lia|exact cod]].
 - destruct (λ_inversion RankSorts _ _ _ typed) as (a & B & dom & body & eq).
   split; [intros r hr; eapply type_rank_shape_bound; eassumption|].
   cbn [maxRankLiteral shape] in literals,size.
   split; [eapply left; eauto; lia|eapply right; [eapply wf_cons; eassumption|
     split; [exact lit|lia]|split; [exact ctx|lia]|lia|lia|exact body]].
 - destruct (app_inversion RankSorts _ _ _ typed) as (A & B & fn & arg & eq).
   cbn [maxRankLiteral shape] in literals,size.
   split; [intros r hr; eapply type_rank_shape_bound; eauto; lia|].
   split; [eapply left|eapply right]; eauto; lia.
Qed.


Fixpoint stamp {n} (t:Term nat n) :=
 match t with
 | 𝓤 i => i | var _ => 0
 | Π A B | lam A B => Nat.max (S(stamp A)) (stamp B)
 | app f u => Nat.max (stamp f)(stamp u)
 end.
Lemma stamp_rename {n} (t:Term nat n):forall m (f:Fin n->Fin m),stamp(rename f t)=stamp t.
Proof. induction t;intros;cbn [rename stamp];f_equal;auto. Qed.
Lemma bounds {n} (t:Term nat n):shape t<=stamp t /\ maxRankLiteral t<=stamp t.
Proof. induction t;cbn [shape maxRankLiteral stamp];lia. Qed.
Theorem raw {c} (t T:Term nat 0):stamp t<=c -> @typ nat RankSorts 0 ε t T -> bounded ε t (S(c+c)).
Proof.
 intros size tt;destruct(bounds t) as [ss ll];split.
 - intros r hr;eapply (type_rank_shape_bound t ε r c c);[constructor|exact I|exact I|lia|lia|exact hr].
 - eapply (interior_shape 0 t ε T c c);[constructor|exact I|exact I|lia|lia|exact tt].
Qed.
Print Assumptions raw.
