(** Closed rank-two tests for individual sort axioms. The wrapper's
    domain raises the formation rank independently of its argument. *)
From Stdlib Require Import PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Ranks.
From PTSrk.PTS Require Import SN.
From PTSrk.Cumulative Require Import Rules Heads Normalization Low.

Fixpoint domain {n} r : Term nat n :=
  match r with 0 => 𝓤 0 | S s => Π (domain s) (𝓤 0) end.

Lemma domain_formed {n} (G : Ctx nat n) r : old G (domain r) (𝓤 r).
Proof.
  induction r; cbn [domain].
  - apply typ_𝓤; reflexivity.
  - eapply typ_Π with (ℓₜ:=r) (ℓᵤ:=0);
      [exact IHr | apply typ_𝓤; reflexivity | reflexivity].
Qed.

Lemma domain_replace {m n} (f : Fin m -> Term nat n) r :
  replace f (domain r) = domain r.
Proof. induction r; cbn; congruence. Qed.
Lemma domain_rename {m n} (f : Fin m -> Fin n) r :
  rename f (domain r) = domain r.
Proof. induction r; cbn; congruence. Qed.

Definition wrap {n} r (X : Term nat n) := Π (domain r) (shift X).
Definition family {n} r : Term nat n := Π (𝓤 (S r)) (𝓤 0).
Definition premise {n} r (i : Fin n) : Term nat n :=
  Π (𝓤 (S r)) (var (fsucc i) $ wrap r (var fzero)).
Definition test i r : Term nat 0 :=
  Π (family r) (Π (premise r fzero) (var (fsucc fzero) $ wrap r (𝓤 i))).
Definition proof i r : Term nat 0 :=
  lam (family r) (lam (premise r fzero) (var fzero $ 𝓤 i)).
Definition G r := ε & family r & premise r fzero.
Definition f : Fin 2 := fsucc fzero.

Lemma family_formed {n} (Γ : Ctx nat n) r : old Γ (family r) (𝓤 1).
Proof.
  eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0); try apply typ_𝓤; reflexivity.
Qed.
Lemma premise_formed r : old (ε & family r) (premise r fzero) (𝓤 1).
Proof.
  eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0); [apply typ_𝓤; reflexivity | | reflexivity].
  eapply (@typ_app nat RankSorts _ _ _ (𝓤 0) _ (𝓤 (S r))).
  - exact (@typ_var nat RankSorts _ (ε & family r & 𝓤 (S r)) (fsucc fzero)).
  - eapply typ_Π with (ℓₜ:=r) (ℓᵤ:=S r).
    + apply domain_formed.
    + exact (@typ_var nat RankSorts _ (ε & family r & 𝓤 (S r) & domain r) (fsucc fzero)).
    + cbn. lia.
Qed.

Theorem old_statement i r : old ε (test i r) (𝓤 2).
Proof.
  eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=2); [apply family_formed | | reflexivity].
  eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=0); [apply premise_formed | | reflexivity].
  eapply (@typ_app nat RankSorts _ _ _ (𝓤 0) _ (𝓤 (S r))).
  - exact (@typ_var nat RankSorts _ (G r) f).
  - eapply typ_Π with (ℓₜ:=r) (ℓᵤ:=0);
      [apply domain_formed | apply typ_𝓤; reflexivity | reflexivity].
Qed.

Lemma open_wrap {n} r (i : Fin n) (u : Term nat n) :
  (var (fsucc i) $ wrap r (var fzero)) ◁ u = var i $ wrap r u.
Proof.
  unfold subst, wrap, shift. cbn. rewrite domain_replace. reflexivity.
Qed.

Section HeadAnalysis.
Variable sig : Sort_sig nat.
Variable r : nat.
Variable base : @axiom nat sig (S r) 0.

Definition possible {n} (Γ : Ctx nat n) (i : Fin n) (T : Term nat n) :=
  (exists s, T =ᵝ 𝓤 s) \/ T =ᵝ family r \/ T =ᵝ premise r i \/
  (exists X, @typ nat sig n Γ X (𝓤 (S r)) /\ T =ᵝ var i $ wrap r X).

Lemma atomic_types {n} (t : Term nat n) (at_head : Atomic t) :
  forall Γ i, (forall j, Γ !! j = family r \/ Γ !! j = premise r i) ->
  forall T, @typ nat sig n Γ t T -> possible Γ i T.
Proof.
  induction at_head; intros Γ i0 vars V ht.
  - destruct (𝓤_inversion sig _ _ ht) as [s [_ eq]]. left. eauto.
  - destruct (Π_inversion sig _ _ _ ht) as [a [b [s [_ [_ [_ eq]]]]]].
    left. eauto.
  - pose proof (var_inversion sig _ _ ht) as eq.
    destruct (vars i) as [lookup | lookup]; rewrite lookup in eq; unfold possible; tauto.
  - destruct (app_inversion sig _ _ _ ht) as [A [B [hf [hx eq]]]].
    destruct (IHat_head Γ i0 vars _ hf) as [[s hr] | [he | [he | [X [_ he]]]]].
    + exfalso. apply (sort_not_product s A B). symmetry. exact hr.
    + destruct (equiv_Π_inversion _ _ _ _ he) as [_ cod].
      left. exists 0. etransitivity; [exact eq |]. exact (replace_equiv _ _ _ cod).
    + destruct (equiv_Π_inversion _ _ _ _ he) as [dom cod].
      right; right; right. exists u. split.
      * eapply typ_conv; [exact hx | apply typ_𝓤; exact base | exact dom].
      * etransitivity; [exact eq |]. rewrite <- open_wrap. exact (replace_equiv _ _ _ cod).
    + exfalso. apply (app_not_product i0 (wrap r X) A B). symmetry. exact he.
Qed.

Lemma last_entry : (G r !! fzero) = premise r f.
Proof.
  change (shift (premise r fzero) = premise r f).
  unfold shift, premise, wrap. cbn. rewrite domain_rename. reflexivity.
Qed.

Lemma recover (total : @Sort_total_sig nat sig) (w : @wf nat sig 2 (G r))
    (Y t : Term nat 2) (normalizes : SN t) :
  @typ nat sig 2 (G r) t (var f $ wrap r Y) ->
  exists X, @typ nat sig 2 (G r) X (𝓤 (S r)) /\ Y =ᵝ X.
Proof.
  intro body. destruct (head_result _ normalizes) as [v [hv [neutral | [A [b ->]]]]];
    pose proof (@subject_reduction' nat _ (G r) sig total _ _ _ body w hv) as tv.
  - assert (vars : forall j, G r !! j = family r \/ G r !! j = premise r f).
    { intros j. dependent elimination j as [fzero | fsucc j].
      - right; exact last_entry.
      - dependent elimination j as [fzero | fsucc j]; [left; reflexivity | dependent elimination j]. }
    destruct (atomic_types _ neutral (G r) f vars _ tv) as [[s e] | [e | [e | [X [typeX e]]]]].
    + exfalso. apply (sort_not_app s f (wrap r Y)). symmetry. exact e.
    + exfalso. exact (app_not_product _ _ _ _ e).
    + exfalso. exact (app_not_product _ _ _ _ e).
    + exists X. split; [exact typeX |].
      apply var_app_inj in e. apply equiv_Π_inversion in e as [_ cod].
      pose proof (replace_equiv (fin_match (𝓤 0) (fun j => var j)) _ _ cod) as lifted.
      change (shift Y ◁ 𝓤 0 =ᵝ shift X ◁ 𝓤 0) in lifted.
      unfold subst, shift in lifted. rewrite !replace_rename in lifted.
      cbn in lifted. rewrite !replace_var in lifted. exact lifted.
  - destruct (λ_inversion sig _ _ _ tv) as [s [Y' [_ [_ e]]]].
    exfalso. exact (app_not_product _ _ _ _ e).
Qed.
End HeadAnalysis.

Module Detect (Law : SortLaw).
Module Norm := Normalization.BySort Law.
Import Norm.View.Spec.

Lemma valid r : @wf nat cumulative _ (G r).
Proof.
  unfold G. eapply wf_cons; [eapply wf_cons; [constructor | apply embed, family_formed]
    | apply embed, premise_formed].
Qed.

Theorem proves i r : Law.allowed i (S r) -> extended ε (proof i r) (test i r).
Proof.
  intro permitted. apply typ_λ with (ℓ:=1); [apply embed, family_formed |].
  apply typ_λ with (ℓ:=1); [apply embed, premise_formed |].
  pose proof (@typ_var nat cumulative _ (G r) fzero) as hyp.
  rewrite last_entry in hyp.
  pose proof (@typ_app nat cumulative _ (G r) _
    (var (fsucc f) $ wrap r (var fzero)) _ (𝓤 (S r)) hyp
    (@typ_𝓤 nat cumulative _ (G r) i (S r) permitted)) as app.
  rewrite open_wrap in app. exact app.
Qed.

Theorem detects i r : (exists t, extended ε t (test i r)) <-> Law.allowed i (S r).
Proof.
  split; [|intro law; exists (proof i r); exact (proves i r law)].
  intros [t ht]. unfold test in ht.
  pose proof (opened cumulative _ _ _ _ (opened cumulative _ _ _ _ ht)) as body.
  destruct (recover cumulative r (Law.ground (S r)) cumulative_total (valid r)
    (𝓤 i) _ (Norm.main_lemma _ _ _ (valid r) body) body) as [X [typeX eq]].
  apply def_equiv_prop in eq as [Z [u p]]. apply sort_reduct in u as ->.
  pose proof (@subject_reduction' nat _ _ cumulative cumulative_total _ _ _ typeX (valid r) p) as h.
  destruct (𝓤_inversion cumulative _ _ h) as [j [law same]].
  apply equiv_𝓤_inversion in same. subst j. exact law.
Qed.
End Detect.

Module Restricted := Detect GroundOnly.
Module Every := Detect AllSorts.

Theorem strict i r :
  old ε (test i r) (𝓤 2) /\ Full.extended ε (proof i r) (test i r) /\
  ~ exists t, extended ε t (test i r).
Proof.
  split; [apply old_statement |]. split; [apply Every.proves; exact I |].
  intro h. exact (Nat.neq_succ_0 r (proj1 (Restricted.detects i r) h)).
Qed.

Print Assumptions strict.
Print Assumptions Restricted.detects.
Print Assumptions Every.detects.

(** Comparing two extensions on original rank-two statements already
    compares their entire sort-axiom relations. *)
Module Compare (Left Right : SortLaw).
Module A := Detect Left.
Module B := Detect Right.
Module S := A.Norm.View.Spec.
Module T := B.Norm.View.Spec.

Theorem inclusion :
  (forall i j, Left.allowed i j -> Right.allowed i j) <->
  (forall C, old ε C (𝓤 2) ->
    (exists t, S.extended ε t C) -> exists t, T.extended ε t C).
Proof.
  split.
  - intros inc. assert (lift : forall n (Γ : Ctx nat n) t V,
        S.extended Γ t V -> T.extended Γ t V).
    { intros n Γ t V h. induction h; unfold T.extended in *; eauto using typ.
      apply typ_𝓤. apply inc; assumption. }
    intros C _ [t ht]. exists t. exact (lift _ _ _ _ ht).
  - intros keep i [|r] ax; [apply Right.ground |].
    apply (proj1 (B.detects i r)), keep.
    + exact (old_statement i r).
    + exact (proj2 (A.detects i r) ax).
Qed.
End Compare.
