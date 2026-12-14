(** The bound is existential separately at each syntactic redex.
    Typed substitution preserves chosen witnesses in the forward direction. *)
From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk.NormalizationComplexity Require Export Greedy.
From PTSrk.Cumulative Require Export Degree.
From PTSrk.Cumulative Require Observation.

Module Images := Observation.BySort AllSorts.
Import Images.
Local Existing Instance Full.cumulative.
Local Existing Instance Full.cumulative_total.

Fixpoint bounded {n} (G : Ctx nat n) (t : Term nat n) d : Prop :=
  match t with
  | 𝓤 _ | var _ => True
  | Π A B | lam A B => bounded G A d /\ bounded (G & A) B d
  | app f u => bounded G f d /\ bounded G u d /\
               (isLambda f = true -> degree G f d)
  end.

Lemma degree_sub {m n} G D (s : Fin m -> Term nat n) t d :
  fits G D s -> degree G t d -> degree D (replace s t) d.
Proof.
  intros hs [T [r [le [ht hT]]]]. exists (replace s T), r.
  split; [exact le |]. split; [exact (instance_type G t T ht n D s hs) |].
  exact (instance_type G T (𝓤 r) hT n D s hs).
Qed.

Definition renames {m n} (G : Ctx nat m) (D : Ctx nat n) (f : Fin m -> Fin n) :=
  fits G D (fun i => var (f i)).

Lemma as_rename {m n} (f : Fin m -> Fin n) (t : Term nat m) :
  replace (fun i => var (f i)) t = rename f t.
Proof. rewrite <- (replace_var t) at 2. rewrite rename_replace. reflexivity. Qed.

Lemma lift_ren {m n} G D (f : Fin m -> Fin n) A :
  renames G D f -> renames (G & A) (D & rename f A) (weak f).
Proof.
  intro h. rewrite <- as_rename. intro i.
  pose proof (fits_under G D (fun j => var (f j)) A h i) as hi.
  assert (e : forall j, @transpose nat m n (fun j => var (f j)) j = var (weak f j)).
  { intro j. dependent elimination j; reflexivity. }
  rewrite e, (replace_ext _ _ e) in hi. exact hi.
Qed.

Lemma lambda_ren {m n} (f : Fin m -> Fin n) (t : Term nat m) :
  isLambda (rename f t) = isLambda t.
Proof. destruct t; reflexivity. Qed.

Lemma rename_bound {m} (t : Term nat m) : forall n G D (f : Fin m -> Fin n) d,
  renames G D f -> bounded G t d -> bounded D (rename f t) d.
Proof.
  induction t; intros k G D r d h b; cbn [rename bounded] in *; try exact I.
  - destruct b. split; [eapply IHt1; eassumption | eapply IHt2; eauto using lift_ren].
  - destruct b. split; [eapply IHt1; eassumption | eapply IHt2; eauto using lift_ren].
  - destruct b as [bf [bx op]]. split; [eapply IHt1; eassumption |].
    split; [eapply IHt2; eassumption |]. rewrite lambda_ren. intro hf.
    rewrite <- as_rename. exact (degree_sub _ _ _ _ _ h (op hf)).
Qed.

Definition safe_images {m n} D (s : Fin m -> Term nat n) d :=
  forall i, bounded D (s i) d /\ (isLambda (s i) = true -> degree D (s i) d).

Lemma lift_images {m n} D (s : Fin m -> Term nat n) A d :
  safe_images D s d -> safe_images (D & A) (transpose s) d.
Proof.
  intros h i. dependent elimination i as [fzero | fsucc i].
  - split; [exact I | discriminate].
  - destruct (h i) as [b head].
    assert (ren : renames D (D & A) fsucc).
    { intro j. rewrite as_rename. exact (typ_var (fsucc j)). }
    cbn [transpose fin_match]. unfold shift. split.
    + exact (rename_bound _ _ _ _ _ _ ren b).
    + rewrite lambda_ren. intro e. rewrite <- as_rename.
      exact (degree_sub _ _ _ _ _ ren (head e)).
Qed.

Lemma replace_bound {m} (t : Term nat m) : forall n G D (s : Fin m -> Term nat n) d,
  fits G D s -> safe_images D s d -> bounded G t d -> bounded D (replace s t) d.
Proof.
  induction t; intros k G D s d h images b; cbn [replace bounded] in *; try exact I.
  - destruct b. split; [eapply IHt1; eassumption |].
    eapply IHt2; eauto using fits_under, lift_images.
  - exact (proj1 (images f)).
  - destruct b. split; [eapply IHt1; eassumption |].
    eapply IHt2; eauto using fits_under, lift_images.
  - destruct b as [bf [bx op]]. split; [eapply IHt1; eassumption |].
    split; [eapply IHt2; eassumption |]. intro e.
    destruct t1; try discriminate e.
    + exact (proj2 (images f) e).
    + eapply degree_sub; [exact h | apply op; reflexivity].
Qed.

Lemma beta_bound {n} (G : Ctx nat n) u A b d :
  Full.extended G u A -> degree G u d ->
  bounded G u d -> bounded (G & A) b d -> bounded G (b ◁ u) d.
Proof.
  intros hu du bu bb. unfold subst. eapply replace_bound; [| |exact bb].
  - intro i. dependent elimination i; cbn [fin_match index ctx_top ctx_pred];
      unfold shift; rewrite replace_rename; cbn; rewrite replace_var; [exact hu | apply typ_var].
  - intro i. dependent elimination i; cbn [fin_match].
    + split; auto.
    + split; [exact I | discriminate].
Qed.

Lemma reduce_domain {n} (G : Ctx nat n) A B t d a :
  wf G -> Full.extended G A (𝓤 a) -> A ↠ᵝ B ->
  bounded (G & A) t d -> bounded (G & B) t d.
Proof.
  intros w ha p b. rewrite <- (rename_id t).
  eapply rename_bound; [| exact b]. intro i. rewrite replace_var.
  dependent elimination i as [fzero | fsucc i].
  - change (Full.extended (G & B) (var fzero) (shift A)).
    eapply typ_conv; [exact (@typ_var nat Full.cumulative _ (G & B) fzero) |
      exact (@weakening nat _ G Full.cumulative _ _ B ha) |].
    change (shift B =ᵝ shift A). symmetry. apply rename_equiv.
    apply def_equiv_prop. exists B. split; [exact p | constructor].
  - exact (@typ_var nat Full.cumulative _ (G & B) (fsucc i)).
Qed.
