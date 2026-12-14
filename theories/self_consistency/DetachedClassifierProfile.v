(** Failure of a common profile bound for detached inputs of the original
    application rule.  The argument, function type, codomain, and visible
    application are normal throughout this family. A complete certificate
    can also retain the instantiated codomain itself. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReductionProfile.

Module DetachedClassifierProfile.
Import PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Definition universe {n} : Term nat n := 𝓤 0.
Definition binary_family {n} : Term nat n := Π universe (Π universe universe).
Definition duplicate {n} (p x : Term nat n) := app (app p x) x.

(** P : U0 -> U0 -> U0, X : U0, F : (z : U0) -> P z z. *)
Definition PX : Ctx nat 2 := (ε & binary_family) & universe.
Definition family_type : Term nat 2 :=
  Π universe (duplicate (var (fsucc (fsucc fzero))) (var fzero)).
Definition context : Ctx nat 3 := PX & family_type.
Definition p : Term nat 3 := var (fsucc (fsucc fzero)).
Definition x : Term nat 3 := var (fsucc fzero).
Definition f : Term nat 3 := var fzero.
Definition codomain : Term nat 4 := duplicate (shift p) (var fzero).

Lemma binary_apply n (G : Ctx nat n) P l r :
  typ G P binary_family -> typ G l universe -> typ G r universe ->
  typ G (app (app P l) r) universe.
Proof.
  intros HP HL HR; change (typ G (app (app P l) r) (subst universe r)).
  apply typ_app with (U:=universe); [|exact HR].
  change (typ G (app P l) (subst (Π universe universe) l)).
  apply typ_app with (U:=universe); assumption.
Qed.

Ltac typed_variable :=
  lazymatch goal with |- typ ?G ?t _ =>
    let subject := eval hnf in t in
    lazymatch subject with var ?i => exact (typ_var (Γ:=G) i) end
  end.

Lemma context_formed : wf context.
Proof.
  assert (HU : forall n (G : Ctx nat n), typ G universe (𝓤 0)) by
    (intros; constructor; reflexivity).
  assert (PB : typ ε binary_family (𝓤 1)).
  { apply typ_Π with (ℓₜ:=0) (ℓᵤ:=1); try apply HU; try reflexivity.
    apply typ_Π with (ℓₜ:=0) (ℓᵤ:=0); try apply HU; reflexivity. }
  apply wf_cons with (ℓ:=1).
  - apply wf_cons with (ℓ:=0); [apply wf_cons with (ℓ:=1); [constructor|exact PB]|apply HU].
  - apply typ_Π with (ℓₜ:=0) (ℓᵤ:=0); try apply HU; try reflexivity.
    apply binary_apply; typed_variable.
Qed.

Lemma literal_function : typ context f (Π universe codomain).
Proof. exact (typ_var (Γ:=context) fzero). Qed.

Fixpoint argument (j : nat) : Term nat 3 :=
  match j with 0 => x | S k => app (app p x) (argument k) end.
Definition visible j := app f (argument j).
Definition hidden j := subst codomain (argument j).
Definition ceiling j := nodes (visible j).

Lemma argument_typed j : typ context (argument j) universe.
Proof.
  induction j as [|j IH]; cbn [argument].
  - typed_variable.
  - apply binary_apply; [typed_variable|typed_variable|exact IH].
Qed.
Lemma codomain_typed : typ (context & universe) codomain universe.
Proof. apply binary_apply; typed_variable. Qed.

Theorem visible_typed j : typ context (visible j) (hidden j).
Proof. apply typ_app with (U:=universe); [exact literal_function|apply argument_typed]. Qed.
Theorem hidden_typed j : typ context (hidden j) universe.
Proof. change (typ context (subst codomain (argument j)) (subst universe (argument j))).
  eapply substitution_lemma; [apply codomain_typed|apply argument_typed]. Qed.

Lemma exact_hidden j : hidden j = duplicate p (argument j).
Proof. reflexivity. Qed.

Lemma argument_size j : nodes (argument j) = 4*j+1.
Proof. induction j; cbn [argument nodes p x] in *; lia. Qed.
Lemma ceiling_size j : ceiling j = 4*j+3.
Proof. unfold ceiling, visible; cbn [nodes f]; rewrite argument_size; lia. Qed.
Lemma hidden_size j : nodes (hidden j) = 8*j+5.
Proof. rewrite exact_hidden; cbn [duplicate nodes p]; rewrite argument_size; lia. Qed.

Lemma argument_normal j : normalb (argument j) = true.
Proof. induction j; cbn [argument normalb isLambda p x]; [reflexivity|now rewrite IHj]. Qed.
Lemma visible_normal j : normalb (visible j) = true.
Proof. unfold visible; cbn [normalb isLambda f]; rewrite argument_normal; reflexivity. Qed.
Lemma hidden_normal j : normalb (hidden j) = true.
Proof. rewrite exact_hidden; cbn [duplicate p normalb isLambda]; rewrite argument_normal; reflexivity. Qed.

Lemma normal_profile n (t : Term nat n) K :
  normalb t=true -> nodes t<=K -> Profile t K K.
Proof.
  intros HN HB l u E; inversion E; subst; [auto with arith|].
  exfalso; eapply normalb_sound; eassumption.
Qed.

(** Taking j positive also fits the full product type of F (seven nodes).
    The hidden classifier exceeds even the larger visible application. *)
Theorem detached_failure j : 1<=j ->
  let K := ceiling j in
  Profile (visible j) K K /\ Profile f K K /\
  Profile (Π universe codomain) K K /\ Profile codomain K K /\
  Profile (@universe 3) K K /\ Profile (argument j) K K /\
  ~Profile (hidden j) K K.
Proof.
  intro Hj; cbn zeta. pose proof (ceiling_size j) as HK.
  repeat apply conj; try solve [apply normal_profile; [apply visible_normal|apply Nat.le_refl]|
    apply normal_profile; [apply argument_normal|rewrite argument_size; lia]|
    apply normal_profile; [reflexivity|change (1<=ceiling j); lia]|
    apply normal_profile; [reflexivity|change (5<=ceiling j); lia]|
    apply normal_profile; [reflexivity|change (7<=ceiling j); lia]].
  intro H; pose proof (profile_nodes _ _ _ _ H); rewrite hidden_size in *; lia.
Qed.

Corollary arbitrarily_large_failure N :
  exists j, N<=ceiling j /\ 1<=j /\ ~Profile (hidden j) (ceiling j) (ceiling j).
Proof.
  exists (S N); split; [rewrite ceiling_size; lia|]. split; [lia|].
  pose proof (detached_failure (S N) ltac:(lia)) as [_ [_ [_ [_ [_ [_ H]]]]]]; exact H.
Qed.

End DetachedClassifierProfile.
Print Assumptions DetachedClassifierProfile.context_formed.
Print Assumptions DetachedClassifierProfile.visible_typed.
Print Assumptions DetachedClassifierProfile.hidden_typed.
Print Assumptions DetachedClassifierProfile.detached_failure.
Print Assumptions DetachedClassifierProfile.arbitrarily_large_failure.
