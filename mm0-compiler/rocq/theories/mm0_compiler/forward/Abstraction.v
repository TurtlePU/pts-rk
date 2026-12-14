From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction Typing Preservation Inversions
  Ranks DefEq Congruence AbstractRewriting.
From PTSrk.Combinatory Require Import Core CatalogueHilbert IdentityCatalogue
  ConstantCatalogue ProductCatalogue SubstitutionCatalogue ContextualHilbert HilbertAbstraction.
From PTSrk.MM0Compiler.Forward Require Import Families Prefixes.

Import ContextualHilbert.
Local Abbreviation v0 := (var fzero).
Local Abbreviation v1 := (var (fsucc fzero)).

(** Read a fixed head's actual declared telescope, one product per argument. *)
Local Ltac use_prefix ctx env label args typed :=
  let rec walk s T xs :=
    lazymatch xs with
    | nil => exact (native_prefix s ctx env label T _ eq_refl typed)
    | Datatypes.cons ?x ?rest =>
      let ty := eval hnf in T in
      lazymatch ty with
      | Π ?D ?B =>
        let h := match goal with H : rich _ x |- _ => constr:(H) end in
        let next := constr:(push _ D x s h) in walk next B rest
      end
    end in
  lazymatch type of ctx with @wf _ _ _ ?Γ =>
    let s := constr:(start Γ) in walk s (CatalogueHilbert.declared_type label) args end.

Local Ltac normalize_type d :=
  cbn in d; unfold subst, shift in d; cbn in d;
  autorewrite with syntax in d; cbn in d;
  repeat rewrite HilbertAbstraction.replace_renaming in d.

Lemma identity {n} {Γ : Ctx nat n} {A a} (ctx : wf Γ) (env : environment Γ)
  (dA : Γ ⊢ A ⇐ 𝓤 a) (ra : rich Γ A) : rich Γ (lam A v0).
Proof.
  pose (d := typ_app _ (Core.identity_typed Γ a) dA).
  eapply reduct; [|exact (HilbertAbstraction.identity_abstract_beta a A)].
  use_prefix ctx env (CatalogueHilbert.Identity (IdentityCatalogue.I1 a)) (A :: nil) d.
Qed.

Lemma constant {n} {Γ : Ctx nat n} {A a M} (ctx : wf Γ) (env : environment Γ)
  (dA : Γ ⊢ A ⇐ 𝓤 a) (ra : rich Γ A) (rm : rich Γ M) : rich Γ (lam A (shift M)).
Proof.
  destruct (classifier rm ctx env) as [T [tm rt]].
  destruct (type_is_correct _ _ tm ctx) as [b dt].
  pose (d := typ_app _ (Core.constant_simple_typed Γ b a) dt).
  pose (e := typ_app _ d dA). normalize_type e.
  pose (f := typ_app _ e tm).
  eapply reduct; [|exact (HilbertAbstraction.constant_abstract_beta a b A T M)].
  use_prefix ctx env (CatalogueHilbert.Constant (ConstantCatalogue.K1 b a))
    (T :: A :: M :: nil) f.
Qed.

Lemma product {n} {Γ : Ctx nat n} {A B a b} (ctx : wf Γ) (env : environment Γ)
  (dA : Γ ⊢ A ⇐ 𝓤 a) (dB : Γ & A ⊢ B ⇐ 𝓤 b)
  (ra : rich Γ A) (rb : rich Γ (lam A B)) : rich Γ (Π A B).
Proof.
  pose (h := typ_app _ (Core.product_typed Γ a b) dA).
  pose (d := typ_app _ h (typ_λ a dA dB)).
  eapply reduct with (M := Core.product a b $ A $ lam A B).
  - use_prefix ctx env (CatalogueHilbert.Product (ProductCatalogue.P1 a b))
      (A :: lam A B :: nil) d.
  - etransitivity; [apply Core.product_beta|apply Π_cong_r, HilbertAbstraction.shifted_lambda_beta].
Qed.

Lemma beta_equiv {n} {t u : Term nat n} : t ↠ᵝ u -> t =ᵝ u.
Proof. intro h; apply def_equiv_prop; exists u; split; [exact h|reflexivity]. Qed.

Lemma converted_argument {n} {Γ : Ctx nat n} {f D E x T} (ctx : wf Γ)
  (fn : Γ ⊢ f ⇐ Π D E) (arg : Γ ⊢ x ⇐ T) (eq : D =ᵝ T) :
  Γ ⊢ f $ x ⇐ subst E x.
Proof.
  destruct (type_is_correct _ _ fn ctx) as [r pr].
  destruct (Π_inversion RankSorts _ _ _ pr) as [a [b [k [_ [dom _]]]]].
  apply (typ_app D fn). eapply typ_conv; [exact arg|exact dom|now symmetry].
Qed.

Lemma substitution_prefix {n} {Γ : Ctx nat n} {A B C f x a b c TC Tf Tx}
  (ctx : wf Γ) (env : environment Γ)
  (dA : Γ ⊢ A ⇐ 𝓤 a) (dB : Γ ⊢ B ⇐ Π A (𝓤 b))
  (dC : Γ ⊢ C ⇐ TC) (df : Γ ⊢ f ⇐ Tf) (dx : Γ ⊢ x ⇐ Tx)
  (hc : HilbertAbstraction.binary_family_type A B c =ᵝ TC)
  (hf : HilbertAbstraction.application_function_type A B C =ᵝ Tf)
  (hx : HilbertAbstraction.application_argument_type A B =ᵝ Tx)
  (ra : rich Γ A) (rb : rich Γ B) (rc : rich Γ C) (rf : rich Γ f) (rx : rich Γ x) :
  rich Γ (Core.substitution a b c $ A $ B $ C $ f $ x).
Proof.
  pose (p := typ_app _ (Core.substitution_typed Γ a b c) dA). normalize_type p.
  pose (q := typ_app _ p dB). normalize_type q.
  pose (r := converted_argument ctx q dC hc). normalize_type r.
  unfold HilbertAbstraction.application_function_type in hf. normalize_type hf.
  pose (s := converted_argument ctx r df hf). normalize_type s.
  pose (t := converted_argument ctx s dx hx).
  use_prefix ctx env (CatalogueHilbert.Substitution
      (SubstitutionCatalogue.make SubstitutionCatalogue.S1 a b c 0))
      (A :: B :: C :: f :: x :: nil) t.
Qed.

(** The domain program may have been recovered from a converted argument.
    Only the annotation A of the lambda in the conclusion is emitted here. *)
Lemma distribute {n} {Γ : Ctx nat n} {A D B C F X a b c}
  (ctx : wf Γ) (env : environment Γ)
  (dA : Γ ⊢ A ⇐ 𝓤 a) (dD : Γ & A ⊢ D ⇐ 𝓤 b) (same : D =ᵝ B)
  (dB : Γ & A ⊢ B ⇐ 𝓤 b) (dC : Γ & A & B ⊢ C ⇐ 𝓤 c)
  (dF : Γ & A ⊢ F ⇐ Π B C) (dX : Γ & A ⊢ X ⇐ B)
  (rA : rich Γ A) (rD : rich Γ (lam A D)) (rC : rich Γ (lam A (lam B C)))
  (rF : rich Γ (lam A F)) (rX : rich Γ (lam A X)) : rich Γ (lam A (F $ X)).
Proof.
  assert (domain : shift (lam A D) $ v0 =ᵝ B).
  { etransitivity; [apply beta_equiv, HilbertAbstraction.shifted_lambda_beta|exact same]. }
  assert (family : HilbertAbstraction.binary_family_type A (lam A D) c =ᵝ Π A (Π B (𝓤 c))).
  { apply pi_congruent; [reflexivity|apply pi_congruent; [exact domain|reflexivity]]. }
  assert (fn : HilbertAbstraction.application_function_type A (lam A D) (lam A (lam B C)) =ᵝ
    Π A (Π B C)).
  { apply pi_congruent; [reflexivity|apply pi_congruent; [exact domain|]].
    apply beta_equiv, HilbertAbstraction.double_shifted_lambda_beta. }
  assert (arg : HilbertAbstraction.application_argument_type A (lam A D) =ᵝ Π A B).
  { apply pi_congruent; [reflexivity|exact domain]. }
  eapply reduct with (M := Core.substitution a b c $ A $ lam A D $ lam A (lam B C) $
    lam A F $ lam A X).
  - exact (substitution_prefix ctx env dA (typ_λ a dA dD) (typ_λ a dA (typ_λ b dB dC))
      (typ_λ a dA dF) (typ_λ a dA dX) family fn arg rA rD rC rF rX).
  - etransitivity; [apply HilbertAbstraction.substitution_abstract_beta|].
    apply λ_cong_r. etransitivity.
    + apply app_cong_l, HilbertAbstraction.shifted_lambda_beta.
    + apply app_cong_r, HilbertAbstraction.shifted_lambda_beta.
Qed.

Theorem bracket {n} {Γ : Ctx nat n} {A a M} (ctx : wf Γ) (env : environment Γ)
  (dA : Γ ⊢ A ⇐ 𝓤 a) (ra : rich Γ A) (program : rich (Γ & A) M) :
  rich Γ (lam A M).
Proof.
  induction program as [r|i|l|m m' rm IHprogram step|B C D f x b c dD eq dB dC df dx rd ihd re ihe rf ihf rx ihx].
  - exact (constant ctx env dA ra (universe Γ r)).
  - dependent elimination i as [fzero|fsucc i].
    + exact (identity ctx env dA ra).
    + exact (constant ctx env dA ra (variable Γ i)).
  - rewrite <- lift_closed_shift. exact (constant ctx env dA ra (atom Γ l)).
  - eapply reduct; [exact IHprogram|apply λ_cong_r; assumption].
  - exact (distribute ctx env dA dD eq dB dC df dx ra ihd ihe ihf ihx).
Qed.

Print Assumptions distribute.
Print Assumptions bracket.
