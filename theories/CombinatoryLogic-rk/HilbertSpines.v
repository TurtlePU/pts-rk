From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction DefEq Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import HilbertApplicative ProductExposure.

(** Exact applicative spines for the independent, recursively typed H+
    certificates.  Every minor keeps its actual [Headed] certificate; every
    type edge in [TypedArguments] is a forward original beta reduction.
    Flattening changes neither the code nor any native expansion. *)
Module HilbertSpines.
Import HilbertApplicative ProductExposure.

Fixpoint code_apps {n} (h : Code n) (xs : list (Code n)) : Code n :=
  match xs with nil => h | List.cons x rest => code_apps (application h x) rest end.

Lemma code_apps_append {n} (xs ys : list (Code n)) h :
  code_apps h (List.app xs ys) = code_apps (code_apps h xs) ys.
Proof. revert h. induction xs; intros h; cbn; [reflexivity | apply IHxs]. Qed.

Lemma code_apps_snoc {n} (xs : list (Code n)) h x :
  code_apps h (List.app xs (List.cons x nil)) = application (code_apps h xs) x.
Proof. rewrite code_apps_append. reflexivity. Qed.

Lemma expand_code_apps {n} (xs : list (Code n)) h :
  expand (code_apps h xs) = apps (expand h) (List.map expand xs).
Proof. revert h. induction xs; intros h; cbn; [reflexivity | apply IHxs]. Qed.

Inductive TypedArguments {n} (Gamma : Ctx nat n) :
  Term nat n -> list (Code n) -> Term nat n -> Type :=
| typed_arguments_done T U : T ↠ᵝ U -> TypedArguments Gamma T nil U
| typed_arguments_apply T A B x xs U :
    T ↠ᵝ Π A B -> Headed Gamma x A ->
    TypedArguments Gamma (subst B (expand x)) xs U ->
    TypedArguments Gamma T (List.cons x xs) U.

Definition typed_arguments_precompose {n} {Gamma : Ctx nat n} T U xs V :
  T ↠ᵝ U -> TypedArguments Gamma U xs V -> TypedArguments Gamma T xs V.
Proof.
  intros r d. destruct d.
  - constructor. eapply rtc_trans; eassumption.
  - eapply typed_arguments_apply; [eapply rtc_trans; eassumption | eassumption | eassumption].
Defined.

Definition typed_arguments_postcompose {n} {Gamma : Ctx nat n} T xs U V :
  TypedArguments Gamma T xs U -> U ↠ᵝ V -> TypedArguments Gamma T xs V.
Proof.
  intros d. revert V. induction d; intros V rUV.
  - constructor. eapply rtc_trans; eassumption.
  - eapply typed_arguments_apply; [eassumption | eassumption | apply IHd; exact rUV].
Defined.

Definition typed_arguments_append {n} {Gamma : Ctx nat n} T xs U ys V :
  TypedArguments Gamma T xs U -> TypedArguments Gamma U ys V ->
  TypedArguments Gamma T (List.app xs ys) V.
Proof.
  intros d. revert ys V. induction d; intros ys V tail; cbn.
  - eapply typed_arguments_precompose; eassumption.
  - eapply typed_arguments_apply; [eassumption | eassumption | apply IHd; exact tail].
Defined.

Definition typed_arguments_headed {n} {Gamma : Ctx nat n} T xs U :
  TypedArguments Gamma T xs U -> forall f,
  Headed Gamma f T -> Headed Gamma (code_apps f xs) U.
Proof.
  intros d. induction d; intros f hf; cbn.
  - exact (headed_reduce hf r).
  - apply IHd. eapply headed_apply; eassumption.
Defined.

Record Spine {n} (Gamma : Ctx nat n) (c : Code n) (U : Term nat n) : Type := {
  spine_head : Code n;
  spine_head_type : Term nat n;
  spine_codes : list (Code n);
  spine_head_derivation : Head Gamma spine_head spine_head_type;
  spine_code : c = code_apps spine_head spine_codes;
  spine_typed : TypedArguments Gamma spine_head_type spine_codes U
}.
Arguments spine_head {n Gamma c U} _.
Arguments spine_head_type {n Gamma c U} _.
Arguments spine_codes {n Gamma c U} _.
Arguments spine_head_derivation {n Gamma c U} _.
Arguments spine_code {n Gamma c U} _.
Arguments spine_typed {n Gamma c U} _.

Definition flatten {n} {Gamma : Ctx nat n} {c U}
  (d : Headed Gamma c U) : Spine Gamma c U.
Proof.
  induction d as [c T h | f T x A B hf IHf r hx IHx | c T U hc IH r].
  - refine {| spine_head := c; spine_head_type := T; spine_codes := nil;
      spine_head_derivation := h; spine_code := eq_refl |}.
    constructor. reflexivity.
  - destruct IHf as [h V xs dh Heq args].
    refine {| spine_head := h; spine_head_type := V; spine_codes := List.app xs (List.cons x nil);
      spine_head_derivation := dh |}.
    + rewrite code_apps_snoc, <- Heq. reflexivity.
    + eapply typed_arguments_append; [exact args |].
      eapply typed_arguments_apply; [exact r | exact hx |].
      constructor. reflexivity.
  - destruct IH as [h V xs dh Heq args].
    refine {| spine_head := h; spine_head_type := V; spine_codes := xs;
      spine_head_derivation := dh; spine_code := Heq |}.
    eapply typed_arguments_postcompose; eassumption.
Defined.

Definition spine_headed {n} {Gamma : Ctx nat n} {c U}
  (s : Spine Gamma c U) : Headed Gamma c U.
Proof.
  destruct s as [h T xs dh Heq args]. rewrite Heq.
  apply (typed_arguments_headed _ _ _ args), headed_head, dh.
Defined.

Theorem spine_expansion {n} {Gamma : Ctx nat n} {c U}
  (s : Spine Gamma c U) :
  expand c = apps (expand (spine_head s)) (List.map expand (spine_codes s)).
Proof.
  destruct s as [h T xs dh Heq args]. cbn. rewrite Heq.
  apply expand_code_apps.
Qed.

(** A propositional view permits beta conversion on intermediate types.
    It is derived from the forward spine, not used to strengthen extraction. *)
Inductive CArguments {n} (Gamma : Ctx nat n) :
  Term nat n -> list (Code n) -> Term nat n -> Prop :=
| carguments_done T U : T =ᵝ U -> CArguments Gamma T nil U
| carguments_apply T A B x xs U :
    T =ᵝ Π A B -> Convertible Gamma x A ->
    CArguments Gamma (subst B (expand x)) xs U ->
    CArguments Gamma T (List.cons x xs) U.

Theorem carguments_pullback {n} {Gamma : Ctx nat n} T T' xs U :
  T =ᵝ T' -> CArguments Gamma T' xs U -> CArguments Gamma T xs U.
Proof.
  intros e d. destruct d.
  - constructor. etransitivity; eassumption.
  - eapply carguments_apply; [etransitivity; eassumption | eassumption | eassumption].
Qed.

Theorem typed_arguments_convertible {n} {Gamma : Ctx nat n} T xs U :
  TypedArguments Gamma T xs U -> CArguments Gamma T xs U.
Proof.
  intro d. induction d.
  - constructor. apply forward_equiv. assumption.
  - eapply carguments_apply.
    + apply forward_equiv. eassumption.
    + apply convertible_headed. eassumption.
    + exact IHd.
Qed.

Theorem carguments_product {n} {Gamma : Ctx nat n} A B x xs U :
  CArguments Gamma (Π A B) (List.cons x xs) U ->
  Convertible Gamma x A /\ CArguments Gamma (subst B (expand x)) xs U.
Proof.
  intro d. inversion d; subst.
  match goal with e : Π _ _ =ᵝ Π _ _ |- _ =>
    destruct (equiv_Π_inversion _ _ _ _ e) as [eA eB] end.
  split.
  - eapply convertible_type; [eassumption | symmetry; exact eA].
  - eapply carguments_pullback; [apply replace_equiv; exact eB | eassumption].
Qed.

Theorem carguments_nil {n} {Gamma : Ctx nat n} T U :
  CArguments Gamma T nil U -> T =ᵝ U.
Proof. intro d. inversion d; assumption. Qed.

Theorem carguments_apply_code {n} {Gamma : Ctx nat n} {f T xs U} :
  Convertible Gamma f T -> CArguments Gamma T xs U ->
  Convertible Gamma (code_apps f xs) U.
Proof.
  intros hf d. revert f hf.
  induction d as [T U e | T A B x xs U e hx d IH]; intros f hf; cbn.
  - eapply convertible_type; eassumption.
  - apply IH. eapply convertible_apply; [|exact hx].
    eapply convertible_type; eassumption.
Qed.

Theorem carguments_sound {n} {Gamma : Ctx nat n} T xs U f :
  CArguments Gamma T xs U -> Convertible Gamma f T ->
  Convertible Gamma (code_apps f xs) U.
Proof. intros d hf. exact (carguments_apply_code hf d). Qed.

Print Assumptions expand_code_apps.
Print Assumptions typed_arguments_headed.
Print Assumptions flatten.
Print Assumptions spine_headed.
Print Assumptions spine_expansion.
Print Assumptions carguments_pullback.
Print Assumptions typed_arguments_convertible.
Print Assumptions carguments_product.
Print Assumptions carguments_apply_code.

End HilbertSpines.
