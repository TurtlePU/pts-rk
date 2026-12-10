From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction DefEq Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import CatalogueHilbert ContextualHilbert.

(** Applicative extraction internal to the independent H+ calculus.
    The extracted expression is certified by H+ itself.  In particular,
    no native typing or correctness-of-types theorem supplies that proof.
    The original subject is reached only by forward beta reduction. *)
Module HilbertApplicative.
Import ContextualHilbert.

Inductive Code (n : nat) : Type :=
| variable : Fin n -> Code n
| universe : nat -> Code n
| scheme : CatalogueHilbert.Label -> Code n
| application : Code n -> Code n -> Code n.
Arguments variable {n} _.
Arguments universe {n} _.
Arguments scheme {n} _.
Arguments application {n} _ _.

Fixpoint expand {n} (c : Code n) : Term nat n :=
  match c with
  | variable i => var i
  | universe r => 𝓤 r
  | scheme l => lift_closed (CatalogueHilbert.subject l)
  | application f x => app (expand f) (expand x)
  end.

Fixpoint rename_code {m n} (rho : Fin m -> Fin n) (c : Code m) : Code n :=
  match c with
  | variable i => variable (rho i)
  | universe r => universe r
  | scheme l => scheme l
  | application f x => application (rename_code rho f) (rename_code rho x)
  end.

Lemma rename_lift_closed {m n} (rho : Fin m -> Fin n) (t : Term nat 0) :
  rename rho (lift_closed t) = lift_closed t.
Proof.
  unfold lift_closed. rewrite rename_comp.
  apply rename_ext. intros i. dependent elimination i.
Qed.

Lemma expand_rename {m n} (rho : Fin m -> Fin n) (c : Code m) :
  expand (rename_code rho c) = rename rho (expand c).
Proof.
  induction c; cbn; try reflexivity.
  - symmetry. apply rename_lift_closed.
  - now rewrite IHc1, IHc2.
Qed.

Definition Extracted {n} (Gamma : Ctx nat n) (M A : Term nat n) : Type :=
  sigT (fun c : Code n =>
      (Derivation Gamma (expand c) A * (expand c ↠ᵝ M))%type).

(** No constructor changes a subject by reduction.  Every application keeps
    the exact original domain/codomain and its actual minor certificate.
    Conversion and reduction affect only the type of the same code. *)
Inductive Clean : forall {n}, Ctx nat n -> Code n -> Term nat n -> Type :=
| clean_universe i : Clean ε (universe i) (𝓤 0)
| clean_scheme l : Clean ε (scheme l) (CatalogueHilbert.declared_type l)
| clean_start {n} {Gamma : Ctx nat n} {A a} :
    Derivation Gamma A (𝓤 a) ->
    Clean (Gamma & A) (variable fzero) (shift A)
| clean_weak {n} {Gamma : Ctx nat n} {c A B b} :
    Clean Gamma c A -> Derivation Gamma B (𝓤 b) ->
    Clean (Gamma & B) (rename_code fsucc c) (shift A)
| clean_apply {n} {Gamma : Ctx nat n} {f x A B} :
    Clean Gamma f (Π A B) -> Clean Gamma x A ->
    Clean Gamma (application f x) (subst B (expand x))
| clean_convert {n} {Gamma : Ctx nat n} {c A B r} :
    Clean Gamma c A -> Derivation Gamma B (𝓤 r) -> A =ᵝ B ->
    Clean Gamma c B
| clean_type_reduction {n} {Gamma : Ctx nat n} {c A B} :
    Clean Gamma c A -> A ↠ᵝ B -> Clean Gamma c B.

Definition forget {n} {Gamma : Ctx nat n} {c A}
  (d : Clean Gamma c A) : Derivation Gamma (expand c) A.
Proof.
  induction d.
  - apply h_universe.
  - cbn. rewrite lift_closed_zero. apply h_scheme.
  - exact (h_start d).
  - rewrite expand_rename. exact (h_weak IHd d0).
  - exact (h_apply IHd1 IHd2).
  - eapply h_convert; eassumption.
  - eapply h_type_reduction; eassumption.
Defined.

Definition Cleaned {n} (Gamma : Ctx nat n) (M A : Term nat n) : Type :=
  sigT (fun c : Code n => (Clean Gamma c A * (expand c ↠ᵝ M))%type).

Definition clean {n} {Gamma : Ctx nat n} {M A}
  (d : Derivation Gamma M A) : Cleaned Gamma M A.
Proof.
  induction d.
  - exists (universe i). cbn. split; [apply clean_universe | reflexivity].
  - exists (scheme l). split; [apply clean_scheme |].
    cbn. rewrite lift_closed_zero. reflexivity.
  - exists (variable fzero). cbn.
    split; [exact (clean_start d) | reflexivity].
  - destruct IHd1 as [c [hc rc]].
    exists (rename_code fsucc c).
    split.
    + exact (clean_weak hc d2).
    + rewrite expand_rename. apply rename_rtc. exact rc.
  - destruct IHd1 as [cf [hf rf]]. destruct IHd2 as [cx [hx rx]].
    exists (application cf cx). cbn. split.
    + eapply clean_type_reduction.
      * exact (clean_apply hf hx).
      * apply rtc_sub. exact rx.
    + transitivity (app f (expand cx)).
      * apply app_cong_l. exact rf.
      * apply app_cong_r. exact rx.
  - destruct IHd1 as [c [hc rc]]. exists c. split; [|exact rc].
    eapply clean_convert; eassumption.
  - destruct IHd as [c [hc rc]]. exists c. split; [exact hc|].
    transitivity M; assumption.
  - destruct IHd as [c [hc rc]]. exists c. split; [|exact rc].
    eapply clean_type_reduction; eassumption.
Defined.

Definition extract {n} {Gamma : Ctx nat n} {M A}
  (d : Derivation Gamma M A) : Extracted Gamma M A.
Proof.
  destruct (clean d) as [c [hc rc]]. exists c.
  split; [exact (forget hc) | exact rc].
Defined.

Theorem derives_extract {n} (Gamma : Ctx nat n) M A :
  Derives Gamma M A -> exists c : Code n,
    Derives Gamma (expand c) A /\ expand c ↠ᵝ M.
Proof.
  intros [d]. destruct (extract d) as [c [hc rc]].
  exists c. split; [constructor; exact hc | exact rc].
Qed.

(** Major premises can be put in a form with NO conversions.  Conversion
    is replaced by a common forward reduct of the requested type and the
    currently inferred type.  Minor proofs remain honest H+ derivations.
    Head certificates are at the final context, so weakening is pushed
    through the whole application spine. *)
Inductive Head {n} (Gamma : Ctx nat n) : Code n -> Term nat n -> Type :=
| head_variable (D : ContextDerivation Gamma) i :
    Head Gamma (variable i) (Gamma !! i)
| head_universe (D : ContextDerivation Gamma) i :
    Head Gamma (universe i) (𝓤 0)
| head_scheme (D : ContextDerivation Gamma) l :
    Head Gamma (scheme l) (lift_closed (CatalogueHilbert.declared_type l)).

Definition head_forget {n} {Gamma : Ctx nat n} {c T}
  (h : Head Gamma c T) : Derivation Gamma (expand c) T.
Proof.
  destruct h; cbn.
  - apply context_variable, D.
  - apply context_universe, D.
  - apply context_scheme, D.
Defined.

Definition head_weak {n} {Gamma : Ctx nat n} {c T A a}
  (h : Head Gamma c T) (dA : Derivation Gamma A (𝓤 a)) :
  Head (Gamma & A) (rename_code fsucc c) (shift T).
Proof.
  destruct h; cbn.
  - exact (@head_variable (S n) (Gamma & A) (context_extend D dA) (fsucc i)).
  - apply head_universe. exact (context_extend D dA).
  - rewrite lift_closed_shift. apply head_scheme. exact (context_extend D dA).
Defined.

Inductive Headed {n} (Gamma : Ctx nat n) : Code n -> Term nat n -> Type :=
| headed_head {c T} : Head Gamma c T -> Headed Gamma c T
| headed_apply {f T x A B} :
    Headed Gamma f T -> T ↠ᵝ Π A B ->
    Headed Gamma x A ->
    Headed Gamma (application f x) (subst B (expand x))
| headed_reduce {c T U} :
    Headed Gamma c T -> T ↠ᵝ U -> Headed Gamma c U.
Arguments headed_head {n Gamma c T} _.
Arguments headed_apply {n Gamma f T x A B} _ _ _.
Arguments headed_reduce {n Gamma c T U} _ _.

Definition headed_forget {n} {Gamma : Ctx nat n} {c T}
  (h : Headed Gamma c T) : Derivation Gamma (expand c) T.
Proof.
  induction h.
  - exact (head_forget h).
  - exact (h_apply (h_type_reduction IHh1 r) IHh2).
  - exact (h_type_reduction IHh r).
Defined.

Definition headed_weak {n} {Gamma : Ctx nat n} {c T A a}
  (h : Headed Gamma c T) (dA : Derivation Gamma A (𝓤 a)) :
  Headed (Gamma & A) (rename_code fsucc c) (shift T).
Proof.
  induction h.
  - exact (headed_head (head_weak h dA)).
  - cbn [rename_code]. unfold shift. rewrite rename_subst.
    rewrite <- expand_rename.
    eapply headed_apply.
    + exact IHh1.
    + exact (rename_rtc fsucc _ _ r).
    + exact IHh2.
  - exact (headed_reduce IHh (rename_rtc fsucc _ _ r)).
Defined.

Lemma forward_equiv {n} (M N : Term nat n) : M ↠ᵝ N -> M =ᵝ N.
Proof.
  intro h. apply def_equiv_prop. exists N. split; [exact h | reflexivity].
Qed.

Theorem strip_conversions {n} {Gamma : Ctx nat n} {c A}
  (d : Clean Gamma c A) : exists T,
    inhabited (Headed Gamma c T) /\ A ↠ᵝ T.
Proof.
  induction d.
  - exists (𝓤 0). split; [constructor; apply headed_head, head_universe,
      context_empty | reflexivity].
  - exists (CatalogueHilbert.declared_type l). split; [|reflexivity].
    constructor. rewrite <- (lift_closed_zero (CatalogueHilbert.declared_type l)).
    apply headed_head, head_scheme, context_empty.
  - exists (shift A). split; [|reflexivity]. constructor.
    apply headed_head.
    exact (@head_variable (S n) (Gamma & A)
      (context_extend (derivation_context d) d) fzero).
  - destruct IHd as [T [[h] r]]. exists (shift T). split.
    + constructor. exact (headed_weak h d0).
    + exact (rename_rtc fsucc _ _ r).
  - destruct IHd1 as [T [[hf] rf]]. destruct IHd2 as [D [[hx] rx]].
    destruct (rtc_Π_repr A T B rf) as [A' [B' e]]. subst T.
    destruct (rtc_Π_inversion A A' B B' rf) as [rA rB].
    assert (eqA : A' =ᵝ D).
    { transitivity A; [symmetry; exact (forward_equiv _ _ rA) |
        exact (forward_equiv _ _ rx)]. }
    apply def_equiv_prop in eqA. destruct eqA as [E [rAE rDE]].
    exists (subst B' (expand x)). split.
    + constructor. eapply headed_apply.
      * exact hf.
      * apply Π_cong_l. exact rAE.
      * exact (headed_reduce hx rDE).
    + apply replace_rtc. exact rB.
  - destruct IHd as [T [[h] rt]].
    assert (eqT : T =ᵝ B).
    { transitivity A; [symmetry; exact (forward_equiv _ _ rt) | assumption]. }
    apply def_equiv_prop in eqT. destruct eqT as [U [rTU rBU]].
    exists U. split; [constructor; exact (headed_reduce h rTU) | exact rBU].
  - destruct IHd as [T [[h] rt]].
    assert (eqT : T =ᵝ B).
    { transitivity A; [symmetry; exact (forward_equiv _ _ rt) |
        exact (forward_equiv _ _ r)]. }
    apply def_equiv_prop in eqT. destruct eqT as [U [rTU rBU]].
    exists U. split; [constructor; exact (headed_reduce h rTU) | exact rBU].
Qed.

Theorem headed_extract {n} {Gamma : Ctx nat n} {M A}
  (d : Derivation Gamma M A) : exists (c : Code n) T,
    inhabited (Headed Gamma c T) /\ expand c ↠ᵝ M /\ A ↠ᵝ T.
Proof.
  destruct (clean d) as [c [hc rc]].
  destruct (strip_conversions hc) as [T [ht rt]].
  exists c, T. split; [exact ht | split; assumption].
Qed.

Definition Convertible {n} (Gamma : Ctx nat n) (c : Code n)
  (A : Term nat n) : Prop :=
  exists T, inhabited (Headed Gamma c T) /\ T =ᵝ A.

Lemma convertible_headed {n} {Gamma : Ctx nat n} {c A} :
  Headed Gamma c A -> Convertible Gamma c A.
Proof. intro h. exists A. split; [constructor; exact h | reflexivity]. Qed.

Lemma convertible_type {n} {Gamma : Ctx nat n} {c A B} :
  Convertible Gamma c A -> A =ᵝ B -> Convertible Gamma c B.
Proof.
  intros [T [h e]] e'. exists T. split; [exact h | transitivity A; assumption].
Qed.

(** This is ordinary application, at forward common reducts of the two
    domain types.  It does not use a native typing or type-formation premise. *)
Theorem convertible_apply {n} {Gamma : Ctx nat n} {f x A B} :
  Convertible Gamma f (Π A B) -> Convertible Gamma x A ->
  Convertible Gamma (application f x) (subst B (expand x)).
Proof.
  intros [Tf [[hf] ef]] [Tx [[hx] ex]].
  apply def_equiv_prop in ef. destruct ef as [U [rf rP]].
  destruct (rtc_Π_repr A U B rP) as [A' [B' e]]. subst U.
  destruct (rtc_Π_inversion A A' B B' rP) as [rA rB].
  assert (eD : Tx =ᵝ A').
  { transitivity A; [exact ex | exact (forward_equiv _ _ rA)]. }
  apply def_equiv_prop in eD. destruct eD as [D [rx rD]].
  exists (subst B' (expand x)). split.
  - constructor. eapply headed_apply.
    + exact hf.
    + transitivity (Π A' B'); [exact rf | apply Π_cong_l; exact rD].
    + exact (headed_reduce hx rx).
  - symmetry. apply forward_equiv, replace_rtc. exact rB.
Qed.

Lemma universe_reduct {n} r (T : Term nat n) :
  𝓤 r ↠ᵝ T -> T = 𝓤 r.
Proof.
  intro h. dependent elimination h; [reflexivity |].
  match goal with s : step _ _ (𝓤 _) _ |- _ => inversion s end.
Qed.

Theorem convertible_sort {n} {Gamma : Ctx nat n} {c r} :
  Convertible Gamma c (𝓤 r) -> inhabited (Headed Gamma c (𝓤 r)).
Proof.
  intros [T [[h] e]]. apply def_equiv_prop in e.
  destruct e as [U [rT rU]]. rewrite (universe_reduct _ _ rU) in rT.
  constructor. exact (headed_reduce h rT).
Qed.

Print Assumptions expand_rename.
Print Assumptions forget.
Print Assumptions clean.
Print Assumptions extract.
Print Assumptions derives_extract.
Print Assumptions head_forget.
Print Assumptions head_weak.
Print Assumptions headed_forget.
Print Assumptions headed_weak.
Print Assumptions strip_conversions.
Print Assumptions headed_extract.
Print Assumptions convertible_apply.
Print Assumptions convertible_sort.
End HilbertApplicative.
