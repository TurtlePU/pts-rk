(** A type-sensitive weak-head criterion for the ORIGINAL annotated PTS.
    No normalization or consistency theorem is used. A closed Bottom candidate
    is tested by applying it to a fresh type variable; a successful weak-head
    result would contradict its ORIGINAL variable classifier. This does not
    prove that those probes terminate and is not an internal PTS soundness
    program. The ordinary identity probe shows why the classifier is essential. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction DefEq Inversions
  Preservation AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRStructural DirectREval.

Module WeakHeadBottomSeparation.
Import CommonCodes Core Structural.

Lemma sort_reduct_equal {n} r (u:Term nat n) :
  𝓤 r ↠ᵝ u -> 𝓤 r=u.
Proof. intro H; inversion H; subst; [reflexivity|inversion H0]. Qed.
Lemma variable_reduct_equal {n} (i:Fin n) (u:Term nat n) :
  var i ↠ᵝ u -> var i=u.
Proof. intro H; inversion H; subst; [reflexivity|inversion H0]. Qed.
Lemma product_not_sort {n} (A:Term nat n) B r : ~ (Π A B =ᵝ 𝓤 r).
Proof.
  intro H; apply def_equiv_prop in H as [u [HP HU]].
  apply sort_reduct_equal in HU; subst u.
  apply rtc_Π_repr in HP as [X [Y H]]; discriminate.
Qed.
Lemma product_not_variable {n} (A:Term nat n) B (i:Fin n) :
  ~ (Π A B =ᵝ var i).
Proof.
  intro H; apply def_equiv_prop in H as [u [HP HV]].
  apply variable_reduct_equal in HV; subst u.
  apply rtc_Π_repr in HP as [X [Y H]]; discriminate.
Qed.
Lemma variable_not_sort {n} (i:Fin n) (r:nat) : ~ (var i =ᵝ 𝓤 r).
Proof.
  intro H; apply def_equiv_prop in H as [u [HV HU]].
  apply variable_reduct_equal in HV; apply sort_reduct_equal in HU.
  congruence.
Qed.

Definition SortLookups {n} (G:Ctx nat n) :=
  forall i, exists r, G!!i=𝓤 r.

Lemma option_map_none {A B:Type} (f:A->B) x :
  option_map f x=None -> x=None.
Proof. destruct x; [discriminate|reflexivity]. Qed.

Lemma head_application_stuck {n} (f u:Term nat n) :
  RkEval.head_step(app f u)=None ->
  RkEval.head_step f=None /\ (forall A b, f<>lam A b).
Proof.
  intro H; split.
  - destruct f; try reflexivity.
    apply option_map_none in H; exact H.
  - intros A b E; subst f; discriminate.
Qed.

(** Only the function spine is inspected. Arguments, product components and
    lambda annotations need not be normal. *)
Lemma head_normal_nonlambda_sort {n} (t:Term nat n) :
  forall G T, SortLookups G -> RkEval.head_step t=None ->
  (forall A b, t<>lam A b) -> Typed G t T -> exists r, T =ᵝ 𝓤 r.
Proof.
  induction t; intros G T HG HN HL HT.
  - destruct (𝓤_inversion RankSorts _ _ HT) as [r [_ HE]].
    now exists r.
  - destruct (Π_inversion RankSorts _ _ _ HT) as [a [b [r [_ [_ [_ HE]]]]]].
    now exists r.
  - pose proof (var_inversion RankSorts _ _ HT) as HE.
    destruct (HG f) as [r Hr]; rewrite Hr in HE; now exists r.
  - exfalso; apply (HL t1 t2); reflexivity.
  - destruct (app_inversion RankSorts _ _ _ HT) as [A [B [HF [_ _]]]].
    destruct (head_application_stuck t1 t2 HN) as [HFN HFL].
    destruct (IHt1 G (Π A B) HG HFN HFL HF) as [r HE].
    exfalso; exact (product_not_sort A B r HE).
Qed.

Theorem head_normal_variable_absent {n} (G:Ctx nat n) (t:Term nat n) i :
  SortLookups G -> RkEval.head_step t=None -> ~ Typed G t(var i).
Proof.
  intros HG HN HT.
  assert (HL:forall A b, t<>lam A b).
  { intros A b E; subst t.
    destruct (λ_inversion RankSorts _ _ _ HT) as [r [B [_ [_ HE]]]].
    apply (product_not_variable A B i); symmetry; exact HE. }
  destruct (head_normal_nonlambda_sort t G (var i) HG HN HL HT) as [r HE].
  exact (variable_not_sort i r HE).
Qed.

Lemma whnf_finished_head {n} fuel (t u:Term nat n) :
  RkEval.whnf fuel t=RkEval.Finished u -> RkEval.head_step u=None.
Proof.
  unfold RkEval.whnf; revert t.
  induction fuel as [|fuel IH]; intros t H;
    cbn [RkEval.run_steps] in H;
    destruct (RkEval.head_step t) as [v|] eqn:E.
  - discriminate.
  - inversion H; subst; exact E.
  - exact (IH v H).
  - inversion H; subst; exact E.
Qed.

Definition probe_context : Ctx nat 1 := ε & 𝓤 0.
Definition probe (t:Term nat 0) : Term nat 1 :=
  app(lift_closed t)(var fzero).
Lemma probe_context_wf : @wf nat RankSorts 1 probe_context.
Proof. apply (wf_cons 0); [constructor|apply tU]. Qed.
Lemma probe_context_sort_lookups : SortLookups probe_context.
Proof.
  intro i; dependent elimination i as [fzero|fsucc j].
  - exists 0; reflexivity.
  - dependent elimination j.
Qed.
Lemma bottom_probe_typed t : Typed ε t Bottom ->
  Typed probe_context (probe t)(var fzero).
Proof.
  intro H; pose proof (lift_closed_typed probe_context t Bottom H) as HF.
  exact (tApp HF (tV probe_context fzero)).
Qed.

Theorem bottom_probe_never_finishes t fuel u :
  Typed ε t Bottom -> RkEval.whnf fuel(probe t)<>RkEval.Finished u.
Proof.
  intros HT HE.
  pose proof (subject_reduction' _ _ _ (bottom_probe_typed t HT)
    probe_context_wf (RkEval.whnf_sound fuel(probe t)u HE)) as HU.
  exact (head_normal_variable_absent probe_context u fzero
    probe_context_sort_lookups (whnf_finished_head fuel(probe t)u HE) HU).
Qed.

(** This is the required separation criterion, with successful evaluation an
    explicit premise. No termination certificate is manufactured. *)
Corollary finished_probe_refutes_bottom t :
  (exists fuel u, RkEval.whnf fuel(probe t)=RkEval.Finished u) ->
  ~ Typed ε t Bottom.
Proof. intros [fuel [u HE]] HT; exact (bottom_probe_never_finishes t fuel u HT HE). Qed.

Definition identity : Term nat 0 := lam(𝓤 0)(var fzero).
Definition identity_type : Term nat 0 := Π (𝓤 0)(𝓤 0).
Lemma identity_typed : Typed ε identity identity_type.
Proof. apply (tLam (a:=0)); [apply tU|exact (tV (ε & 𝓤 0) fzero)]. Qed.
Lemma identity_probe_typed : Typed probe_context(probe identity)(𝓤 0).
Proof.
  exact (tApp (lift_closed_typed probe_context identity identity_type identity_typed)
    (tV probe_context fzero)).
Qed.
Lemma identity_probe_finishes :
  RkEval.whnf 1(probe identity)=RkEval.Finished(var fzero).
Proof. reflexivity. Qed.
Theorem identity_not_bottom : ~ Typed ε identity Bottom.
Proof.
  apply finished_probe_refutes_bottom; exists 1,(var fzero).
  exact identity_probe_finishes.
Qed.

End WeakHeadBottomSeparation.
Print Assumptions WeakHeadBottomSeparation.head_normal_variable_absent.
Print Assumptions WeakHeadBottomSeparation.bottom_probe_never_finishes.
Print Assumptions WeakHeadBottomSeparation.identity_not_bottom.
