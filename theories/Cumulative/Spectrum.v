(** The complete ambiguity of a typable subject, modulo beta.
    A flexible family has one free *index*, at the end of a fixed
    telescope. Its domains may depend on the preceding parameters. *)
From Stdlib Require Import PeanoNat Lia.
From PTSrk.Cumulative Require Import Rules Heads.

Inductive telescope (n : nat) :=
| tip
| bind (A : Term nat n) (p : telescope (S n)).
Arguments tip {n}.
Arguments bind {n} A p.

Fixpoint fill {n} (p : telescope n) k : Term nat n :=
  match p with
  | tip => 𝓤 k
  | bind A b => Π A (fill b k)
  end.

Fixpoint inst {m n} (s : Fin m -> Term nat n) (p : telescope m) : telescope n :=
  match p with
  | tip => tip
  | bind A b => bind (replace s A) (inst (transpose s) b)
  end.

Lemma fill_inst {m n} (s : Fin m -> Term nat n) (p : telescope m) k :
  fill (inst s p) k = replace s (fill p k).
Proof.
  revert n s. induction p; intros; cbn; [reflexivity | rewrite IHp; reflexivity].
Qed.

Definition family_of {n} (sig : Sort_sig nat) (G : Ctx nat n) t :=
  (exists R, @typ nat sig n G t R /\ forall T, @typ nat sig n G t T -> T =ᵝ R) \/
  (exists (p : telescope n) m,
    (forall k, m <= k -> @typ nat sig n G t (fill p k)) /\
    (forall T, @typ nat sig n G t T -> exists k, m <= k /\ T =ᵝ fill p k)).

Lemma least_sort {n} sig (G : Ctx nat n) t a :
  family_of sig G t -> @typ nat sig n G t (𝓤 a) ->
  exists r, @typ nat sig n G t (𝓤 r) /\ forall k, @typ nat sig n G t (𝓤 k) -> r <= k.
Proof.
  intros [[R [_ exactR]] | [p [m [each cover]]]] ha.
  - exists a. split; [exact ha |]. intros k hk.
    assert (e : @𝓤 nat n a =ᵝ 𝓤 k).
    { transitivity R; [exact (exactR _ ha) | symmetry; exact (exactR _ hk)]. }
    apply equiv_𝓤_inversion in e. lia.
  - destruct p as [|A b].
    + exists m. split; [exact (each m (Nat.le_refl _)) |].
      intros k hk. destruct (cover _ hk) as [j [le e]]. cbn in e.
      apply equiv_𝓤_inversion in e. lia.
    + destruct (cover _ ha) as [j [_ e]]. exfalso. exact (sort_not_product _ _ _ e).
Qed.

Module BySort (Law : SortLaw).
Module Spec := WithSorts Law.
Import Spec.
Local Existing Instance cumulative.
Local Existing Instance cumulative_total.

Lemma application {n} (G : Ctx nat n) f u A B :
  wf G -> family_of cumulative G f ->
  extended G f (Π A B) -> extended G u A -> family_of cumulative G (f $ u).
Proof.
  intros w [[R [_ exactR]] | [p [m [each cover]]]] hf hu.
  - left. exists (B ◁ u). split; [eapply typ_app; eassumption |].
    intros V hv. destruct (app_inversion cumulative _ _ _ hv) as [C [D [h [_ e]]]].
    assert (same : Π C D =ᵝ Π A B).
    { transitivity R; [apply exactR; exact h | symmetry; apply exactR; exact hf]. }
    destruct (equiv_Π_inversion _ _ _ _ same) as [_ cod].
    etransitivity; [exact e | exact (replace_equiv _ _ _ cod)].
  - destruct (cover _ hf) as [k [_ eq]]. destruct p as [|C p].
    + exfalso. apply (sort_not_product k A B). symmetry; exact eq.
    + destruct (equiv_Π_inversion _ _ _ _ eq) as [dom _].
      destruct (type_is_correct _ _ (each m (Nat.le_refl m)) w) as [j formed].
      destruct (Π_inversion cumulative _ _ _ formed) as [c [? [? [_ [hc _]]]]].
      assert (arg : extended G u C).
      { eapply typ_conv; [exact hu | exact hc | exact dom]. }
      right. exists (inst (fin_match u (fun x => var x)) p), m. split.
      * intros l le. rewrite fill_inst. exact (@typ_app nat cumulative _ G f (fill p l)
          u C (each l le) arg).
      * intros V hv. destruct (app_inversion cumulative _ _ _ hv) as [D [E [h [_ e]]]].
        destruct (cover _ h) as [l [le he]]. exists l. split; [exact le |].
        destruct (equiv_Π_inversion _ _ _ _ he) as [_ cod]. rewrite fill_inst.
        etransitivity; [exact e | exact (replace_equiv _ _ _ cod)].
Qed.

Lemma abstraction {n} (G : Ctx nat n) A b a :
  extended G A (𝓤 a) -> family_of cumulative (G & A) b -> family_of cumulative G (lam A b).
Proof.
  intros ha [[R [hr exactR]] | [p [m [each cover]]]].
  - left. exists (Π A R). split; [eapply typ_λ; eassumption |].
    intros T ht. destruct (λ_inversion cumulative _ _ _ ht) as [? [V [_ [body e]]]].
    transitivity (Π A V); [exact e |]. cong_simple. exact (exactR V body).
  - right. exists (bind A p), m. split.
    + intros k le. eapply typ_λ; [exact ha |exact (each k le)].
    + intros T ht. destruct (λ_inversion cumulative _ _ _ ht) as [? [V [_ [body e]]]].
      destruct (cover _ body) as [k [le same]]. exists k. split; [exact le |].
      transitivity (Π A V); [exact e |]. cbn. cong_simple. exact same.
Qed.

Theorem classifier
    (axioms : forall i, (forall j, Law.allowed i j -> j = 0) \/ (forall j, Law.allowed i j))
    {n} (t : Term nat n) :
  forall G T, wf G -> extended G t T -> family_of cumulative G t.
Proof.
  induction t as [n i | n A ihA B ihB | n x | n A ihA b ih | n f ih u ihu]; intros G T w h.
  - destruct (axioms i) as [only | every].
    + left. exists (𝓤 0). split; [apply typ_𝓤; apply Law.ground |].
      intros V hv. destruct (𝓤_inversion cumulative _ _ hv) as [j [hj e]].
      rewrite (only j hj) in e. exact e.
    + right. exists tip, 0. split; [intros; apply typ_𝓤, every |].
      intros V hv. destruct (𝓤_inversion cumulative _ _ hv) as [j [_ e]].
      exists j. split; [lia | exact e].
  - destruct (Π_inversion cumulative _ _ _ h) as [a [b [c [_ [ha [hb _]]]]]].
    destruct (least_sort _ _ _ a (ihA _ _ w ha) ha) as [x [hx lo]].
    destruct (least_sort _ _ _ b (ihB _ _ (wf_cons _ w ha) hb) hb) as [y [hy hi]].
    right. exists tip, (Nat.max (S x) y). split.
    + intros k le. exact (typ_Π x y k hx hy le).
    + intros V hv. destruct (Π_inversion cumulative _ _ _ hv)
        as [i [j [k [bound [p [q eq]]]]]].
      exists k. split; [|exact eq]. change (Nat.max (S i) j <= k) in bound.
      specialize (lo i p). specialize (hi j q). lia.
  - left. exists (G !! x). split; [apply typ_var |].
    intros V hv. exact (var_inversion cumulative _ _ hv).
  - destruct (λ_inversion cumulative _ _ _ h) as [a [V [ha [body _]]]].
    exact (abstraction G A b a ha (ih _ _ (wf_cons _ w ha) body)).
  - destruct (app_inversion cumulative _ _ _ h) as [A [B [hf [hu _]]]].
    exact (application G f u A B w (ih _ _ w hf) hf hu).
Qed.
End BySort.

Module Restricted := BySort GroundOnly.
Module Every := BySort AllSorts.

Theorem product_only {n} (t : Term nat n) G T :
  @wf nat cumulative _ G -> extended G t T -> family_of cumulative G t.
Proof. exact (Restricted.classifier (fun i => or_introl (fun j h => h)) t G T). Qed.
Theorem all_sorts {n} (t : Term nat n) G T :
  @wf nat Full.cumulative _ G -> Full.extended G t T -> family_of Full.cumulative G t.
Proof. exact (Every.classifier (fun i => or_intror (fun j => I)) t G T). Qed.

Print Assumptions product_only.
Print Assumptions all_sorts.
