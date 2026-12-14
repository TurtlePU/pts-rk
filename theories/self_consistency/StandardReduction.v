(** Finite standard-reduction data for the ORIGINAL annotated terms.
    Head paths precede structural descent; their endpoints need not be normal.
    This is untyped reduction data, not a source typing or admission premise. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectREval.

Module StandardReduction.

Inductive Head {n} : Term nat n -> Term nat n -> Type :=
| head_refl t : Head t t
| head_cons t u v : RkEval.head_step t=Some u -> Head u v -> Head t v.

Fixpoint head_count {n t u} (h : @Head n t u) : nat :=
  match h with head_refl _ => 0 | head_cons _ _ _ _ q => S (head_count q) end.

Inductive Std : forall {n}, Term nat n -> Term nat n -> Type :=
| std_sort {n} t i : @Head n t (𝓤 i) -> Std t (𝓤 i)
| std_var {n} t i : @Head n t (var i) -> Std t (var i)
| std_pi {n} t A B C D : @Head n t (Π A B) -> Std A C -> Std B D -> Std t (Π C D)
| std_lam {n} t A b C d : @Head n t (lam A b) -> Std A C -> Std b d -> Std t (lam C d)
| std_app {n} t f u g v : @Head n t (app f u) -> Std f g -> Std u v -> Std t (app g v).

Fixpoint count {n t u} (p : @Std n t u) : nat :=
  match p with
  | std_sort _ _ h | std_var _ _ h => head_count h
  | std_pi _ _ _ _ _ h p q | std_lam _ _ _ _ _ h p q
  | std_app _ _ _ _ _ h p q => head_count h+count p+count q
  end.

Fixpoint head_append {n t u v} (p : @Head n t u) (q : Head u v) {struct p} : Head t v.
Proof. destruct p as [t|t u z E p]; [exact q | exact (head_cons _ _ _ E (@head_append _ _ _ _ p q))]. Defined.

Lemma head_append_count n t u v (p : @Head n t u) (q : Head u v) :
  head_count (@head_append _ _ _ _ p q)=head_count p+head_count q.
Proof.
  induction p; [reflexivity |].
  change (S (head_count (@head_append _ _ _ _ p q))=S (head_count p+head_count q)).
  now rewrite IHp.
Qed.

Definition prepend {n t u v} (h : @Head n t u) (p : Std u v) : Std t v.
Proof.
  destruct p.
  - exact (std_sort _ _ (head_append h h0)).
  - exact (std_var _ _ (head_append h h0)).
  - exact (std_pi _ _ _ _ _ (head_append h h0) p1 p2).
  - exact (std_lam _ _ _ _ _ (head_append h h0) p1 p2).
  - exact (std_app _ _ _ _ _ (head_append h h0) p1 p2).
Defined.

Lemma prepend_count n t u v (h : @Head n t u) (p : Std u v) :
  count (prepend h p)=head_count h+count p.
Proof. destruct p; cbn [prepend count]; rewrite head_append_count; lia. Qed.

Fixpoint identity {n} (t : Term nat n) : Std t t :=
  match t with
  | 𝓤 i => std_sort _ i (head_refl _)
  | var i => std_var _ i (head_refl _)
  | Π A B => std_pi _ _ _ _ _ (head_refl _) (identity A) (identity B)
  | lam A b => std_lam _ _ _ _ _ (head_refl _) (identity A) (identity b)
  | app f u => std_app _ _ _ _ _ (head_refl _) (identity f) (identity u)
  end.

Lemma identity_count n (t : Term nat n) : count (identity t)=0.
Proof. induction t; cbn [identity count head_count]; try rewrite IHt1,IHt2; reflexivity. Qed.

Lemma head_step_rename n (t u : Term nat n) : RkEval.head_step t=Some u ->
  forall m (rho : Fin n -> Fin m), RkEval.head_step (rename rho t)=Some (rename rho u).
Proof.
  revert u; induction t; intros u H m rho; try discriminate.
  destruct t1; try discriminate.
  - inversion H; cbn [rename RkEval.head_step]; now rewrite rename_subst.
  - change (option_map (fun f=>app f t2) (RkEval.head_step (app t1_1 t1_2))=Some u) in H.
    destruct (RkEval.head_step (app t1_1 t1_2)) as [f|] eqn:E; try discriminate.
    inversion H; subst u.
    change (option_map (fun f=>app f (rename rho t2))
      (RkEval.head_step (rename rho (app t1_1 t1_2)))=Some (app (rename rho f) (rename rho t2))).
    now rewrite (IHt1 _ eq_refl _ rho).
Qed.

Fixpoint head_rename {n t u} (h : @Head n t u) m (rho : Fin n -> Fin m) {struct h} :
  Head (rename rho t) (rename rho u).
Proof. destruct h; [constructor | econstructor; [eapply head_step_rename; eassumption | exact (@head_rename _ _ _ h _ rho)]]. Defined.

Lemma head_rename_count n t u (h : @Head n t u) m rho :
  head_count (head_rename h m rho)=head_count h.
Proof.
  induction h; [reflexivity |].
  change (S (head_count (head_rename h m rho))=S (head_count h)); now rewrite IHh.
Qed.

Fixpoint renamed {n t u} (p : @Std n t u) : forall m (rho : Fin n -> Fin m),
  Std (rename rho t) (rename rho u).
Proof.
  destruct p; intros m rho; cbn [rename]; econstructor;
    first [exact (head_rename h _ rho) | exact (@renamed _ _ _ p1 _ _) | exact (@renamed _ _ _ p2 _ _)].
Defined.

Lemma renamed_count n t u (p : @Std n t u) : forall m rho,
  count (renamed p m rho)=count p.
Proof.
  induction p; intros m rho; cbn [renamed count].
  all: pose proof (head_rename_count _ _ _ h m rho) as HH.
  all: try rewrite IHp1,IHp2; try exact HH.
  all: apply f_equal2; [apply f_equal2; [exact HH | reflexivity] | reflexivity].
Qed.

Lemma head_step_replace n (t u : Term nat n) : RkEval.head_step t=Some u ->
  forall m (sigma : Fin n -> Term nat m), RkEval.head_step (replace sigma t)=Some (replace sigma u).
Proof.
  revert u; induction t; intros u H m sigma; try discriminate.
  destruct t1; try discriminate.
  - inversion H; cbn [replace RkEval.head_step]; now rewrite replace_subst.
  - change (option_map (fun f=>app f t2) (RkEval.head_step (app t1_1 t1_2))=Some u) in H.
    destruct (RkEval.head_step (app t1_1 t1_2)) as [f|] eqn:E; try discriminate.
    inversion H; subst u.
    change (option_map (fun f=>app f (replace sigma t2))
      (RkEval.head_step (replace sigma (app t1_1 t1_2)))=Some (app (replace sigma f) (replace sigma t2))).
    now rewrite (IHt1 _ eq_refl _ sigma).
Qed.

Fixpoint head_replace {n t u} (h : @Head n t u) m (sigma : Fin n -> Term nat m) {struct h} :
  Head (replace sigma t) (replace sigma u).
Proof. destruct h; [constructor | econstructor; [eapply head_step_replace; eassumption | exact (@head_replace _ _ _ h _ sigma)]]. Defined.

Lemma head_replace_count n t u (h : @Head n t u) m sigma :
  head_count (head_replace h m sigma)=head_count h.
Proof.
  induction h; [reflexivity |].
  change (S (head_count (head_replace h m sigma))=S (head_count h)); now rewrite IHh.
Qed.

Definition lift_environment n m (sigma tau : Fin n -> Term nat m)
  (env : forall i, Std (sigma i) (tau i)) :
  forall i, Std (transpose sigma i) (transpose tau i).
Proof.
  intro i; dependent elimination i as [fzero | fsucc i]; cbn [transpose fin_match].
  - exact (identity (var fzero)).
  - exact (renamed (env i) _ fsucc).
Defined.

Lemma lift_environment_count n m sigma tau env c :
  (forall i, count (env i)<=c) ->
  forall i, count (@lift_environment n m sigma tau env i)<=c.
Proof.
  intros H i; dependent elimination i as [fzero | fsucc i]; cbn [lift_environment].
  - rewrite identity_count; lia.
  - change (count (renamed (env i) (S m) fsucc)<=c).
    rewrite renamed_count; apply H.
Qed.

Fixpoint replaced {n t u} (p : @Std n t u) : forall m
  (sigma tau : Fin n -> Term nat m), (forall i, Std (sigma i) (tau i)) ->
  Std (replace sigma t) (replace tau u).
Proof.
  destruct p; intros m sigma tau env; cbn [replace].
  - exact (std_sort _ _ (head_replace h _ sigma)).
  - exact (prepend (head_replace h _ sigma) (env i)).
  - eapply std_pi; [exact (head_replace h _ sigma) | exact (@replaced _ _ _ p1 _ _ _ env) | exact (@replaced _ _ _ p2 _ _ _ (lift_environment _ _ _ _ env))].
  - eapply std_lam; [exact (head_replace h _ sigma) | exact (@replaced _ _ _ p1 _ _ _ env) | exact (@replaced _ _ _ p2 _ _ _ (lift_environment _ _ _ _ env))].
  - eapply std_app; [exact (head_replace h _ sigma) | exact (@replaced _ _ _ p1 _ _ _ env) | exact (@replaced _ _ _ p2 _ _ _ env)].
Defined.

Lemma replaced_count n t u (p : @Std n t u) : forall m sigma tau env c,
  (forall i, count (env i)<=c) ->
  count (replaced p m sigma tau env)<=count p+nodes u*c.
Proof.
  induction p; intros m sigma tau env c HE; cbn [replaced count nodes].
  - change (head_count (head_replace h m sigma)<=head_count h+1*c).
    rewrite head_replace_count; lia.
  - change (count (prepend (head_replace h m sigma) (env i))<=head_count h+1*c).
    rewrite prepend_count,head_replace_count.
    change (head_count h+count (env i)<=head_count h+1*c).
    rewrite Nat.mul_1_l; apply Nat.add_le_mono_l,HE.
  - change (head_count (head_replace h m sigma)+count (replaced p1 m sigma tau env)+
      count (replaced p2 (S m) (transpose sigma) (transpose tau) (lift_environment _ _ _ _ env))<=head_count h+count p1+count p2+S (nodes C+nodes D)*c).
    rewrite head_replace_count.
    pose proof (IHp1 _ _ _ env c HE); pose proof (IHp2 _ _ _ _ c (lift_environment_count _ _ _ _ _ _ HE)); nia.
  - change (head_count (head_replace h m sigma)+count (replaced p1 m sigma tau env)+
      count (replaced p2 (S m) (transpose sigma) (transpose tau) (lift_environment _ _ _ _ env))<=head_count h+count p1+count p2+S (nodes C+nodes d)*c).
    rewrite head_replace_count.
    pose proof (IHp1 _ _ _ env c HE); pose proof (IHp2 _ _ _ _ c (lift_environment_count _ _ _ _ _ _ HE)); nia.
  - change (head_count (head_replace h m sigma)+count (replaced p1 m sigma tau env)+
      count (replaced p2 m sigma tau env)<=head_count h+count p1+count p2+S (nodes g+nodes v)*c).
    rewrite head_replace_count.
    pose proof (IHp1 _ _ _ env c HE); pose proof (IHp2 _ _ _ env c HE); nia.
Qed.

End StandardReduction.
Print Assumptions StandardReduction.replaced.
Print Assumptions StandardReduction.replaced_count.
