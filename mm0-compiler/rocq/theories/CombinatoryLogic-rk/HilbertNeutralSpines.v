From Stdlib Require Import Lists.List.
From PTSrk Require Import Syntax Context Reduction DefEq.
From PTSrk.Combinatory Require Import Core ProductCatalogue IdentityCatalogue
  ConstantCatalogue SubstitutionCatalogue CatalogueHilbert CatalogueShapes
  ContextualHilbert HilbertAbstraction HilbertApplicative HilbertSpines HilbertNeutral.

(** Saturated neutral heads shorten to the SAME actual argument codes.
    This is a finite typed replay, not an assumption about arbitrary H+
    deduction or a replacement of the target Hilbert relation. *)
Module HilbertNeutralSpines.
Import ContextualHilbert HilbertAbstraction HilbertApplicative HilbertSpines HilbertNeutral.

Lemma next_argument {n} {Gamma : Ctx nat n} A B xs r :
  CArguments Gamma (Π A B) xs (𝓤 r) ->
  exists x rest, xs = List.cons x rest /\ Convertible Gamma x A /\
    CArguments Gamma (subst B (expand x)) rest (𝓤 r).
Proof.
  destruct xs as [|x rest]; intro h.
  - exfalso. apply (product_not_sort A B r). exact (carguments_nil _ _ h).
  - exists x, rest. split; [reflexivity | exact (carguments_product _ _ _ _ _ h)].
Qed.

Local Ltac normalize h :=
  cbn in h; unfold subst, shift in h; cbn in h;
  autorewrite with syntax in h; cbn in h;
  repeat rewrite replace_renaming in h.

Local Ltac take_argument h x rest hx :=
  let e := fresh "eqargs" in let tail := fresh "tail" in
  destruct (next_argument _ _ _ _ h) as [x [rest [e [hx tail]]]];
  clear h; subst; rename tail into h; normalize h.

Theorem i1_shortening {n} {Gamma : Ctx nat n} a xs r :
  CArguments Gamma (lift_closed (CatalogueHilbert.declared_type
    (CatalogueHilbert.Identity (IdentityCatalogue.I1 a)))) xs (𝓤 r) ->
  exists c, Convertible Gamma c (𝓤 r) /\
    Strict (expand (code_apps (scheme (CatalogueHilbert.Identity (IdentityCatalogue.I1 a))) xs))
      (expand c).
Proof.
  intro h. cbn [lift_closed CatalogueHilbert.declared_type IdentityCatalogue.declared_type
    Core.identity_type] in h.
  take_argument h A xs1 hA. take_argument h x xs2 hx.
  exists (code_apps x xs2). split.
  - exact (carguments_apply_code hx h).
  - apply (applications_strict xs2). apply i1_strict.
Qed.

Definition Shortening {n} (Gamma : Ctx nat n) l (xs : list (Code n)) r : Prop :=
  exists c, Convertible Gamma c (𝓤 r) /\
    Strict (expand (code_apps (scheme l) xs)) (expand c).

Theorem i4_shortening {n} {Gamma : Ctx nat n} a xs r :
  CArguments Gamma (lift_closed (CatalogueHilbert.declared_type
    (CatalogueHilbert.Identity (IdentityCatalogue.I4 a)))) xs (𝓤 r) ->
  Shortening Gamma (CatalogueHilbert.Identity (IdentityCatalogue.I4 a)) xs r.
Proof.
  intro h. cbn [lift_closed CatalogueHilbert.declared_type IdentityCatalogue.declared_type] in h.
  take_argument h A xs1 hA. take_argument h x xs2 hx.
  exists (code_apps A xs2). split.
  - exact (carguments_apply_code hA h).
  - apply (applications_strict xs2). apply i4_strict.
Qed.

Theorem k1_shortening {n} {Gamma : Ctx nat n} a b xs r :
  CArguments Gamma (lift_closed (CatalogueHilbert.declared_type
    (CatalogueHilbert.Constant (ConstantCatalogue.K1 a b)))) xs (𝓤 r) ->
  Shortening Gamma (CatalogueHilbert.Constant (ConstantCatalogue.K1 a b)) xs r.
Proof.
  intro h. cbn [lift_closed CatalogueHilbert.declared_type ConstantCatalogue.declared_type
    Core.constant_simple_type] in h.
  take_argument h A xs1 hA. take_argument h B xs2 hB.
  take_argument h x xs3 hx. take_argument h y xs4 hy.
  exists (code_apps x xs4). split.
  - exact (carguments_apply_code hx h).
  - apply (applications_strict xs4). apply k1_strict.
Qed.

Theorem k6_shortening {n} {Gamma : Ctx nat n} a b xs r :
  CArguments Gamma (lift_closed (CatalogueHilbert.declared_type
    (CatalogueHilbert.Constant (ConstantCatalogue.K6 a b)))) xs (𝓤 r) ->
  Shortening Gamma (CatalogueHilbert.Constant (ConstantCatalogue.K6 a b)) xs r.
Proof.
  intro h. cbn [lift_closed CatalogueHilbert.declared_type ConstantCatalogue.declared_type] in h.
  take_argument h A xs1 hA. take_argument h B xs2 hB.
  take_argument h x xs3 hx. take_argument h y xs4 hy.
  exists (code_apps A xs4). split.
  - exact (carguments_apply_code hA h).
  - apply (applications_strict xs4). apply k6_strict.
Qed.

Theorem p6_shortening {n} {Gamma : Ctx nat n} a b xs r :
  CArguments Gamma (lift_closed (CatalogueHilbert.declared_type
    (CatalogueHilbert.Product (ProductCatalogue.P6 a b)))) xs (𝓤 r) ->
  Shortening Gamma (CatalogueHilbert.Product (ProductCatalogue.P6 a b)) xs r.
Proof.
  intro h. cbn [lift_closed CatalogueHilbert.declared_type ProductCatalogue.declared_type] in h.
  take_argument h A xs1 hA. take_argument h B xs2 hB. take_argument h x xs3 hx.
  exists (code_apps (application B x) xs3). split.
  - apply (carguments_apply_code (product_body b hB hx) h).
  - apply (applications_strict xs3). apply p6_strict.
Qed.

Theorem s1_shortening {n} {Gamma : Ctx nat n} a b c d xs r :
  CArguments Gamma (lift_closed (CatalogueHilbert.declared_type
    (CatalogueHilbert.Substitution
      (SubstitutionCatalogue.make SubstitutionCatalogue.S1 a b c d)))) xs (𝓤 r) ->
  Shortening Gamma (CatalogueHilbert.Substitution
    (SubstitutionCatalogue.make SubstitutionCatalogue.S1 a b c d)) xs r.
Proof.
  intro h. cbn [lift_closed CatalogueHilbert.declared_type SubstitutionCatalogue.declared_type
    Core.substitution_type] in h.
  take_argument h A xs1 hA. take_argument h B xs2 hB. take_argument h C xs3 hC.
  take_argument h f xs4 hf. take_argument h g xs5 hg. take_argument h x xs6 hx.
  assert (hf' : Convertible Gamma f
    (application_function_type (expand A) (expand B) (expand C))).
  { unfold application_function_type, shift. rewrite rename_comp. exact hf. }
  exists (code_apps (application (application f x) (application g x)) xs6). split.
  - apply (carguments_apply_code (substitution_body hf' hg hx) h).
  - apply (applications_strict xs6). apply s1_strict.
Qed.

Theorem s8_shortening {n} {Gamma : Ctx nat n} a b c d xs r :
  CArguments Gamma (lift_closed (CatalogueHilbert.declared_type
    (CatalogueHilbert.Substitution
      (SubstitutionCatalogue.make SubstitutionCatalogue.S8 a b c d)))) xs (𝓤 r) ->
  Shortening Gamma (CatalogueHilbert.Substitution
    (SubstitutionCatalogue.make SubstitutionCatalogue.S8 a b c d)) xs r.
Proof.
  intro h. cbn [lift_closed CatalogueHilbert.declared_type SubstitutionCatalogue.declared_type
    SubstitutionCatalogue.ground_prefix SubstitutionCatalogue.prefix6
    SubstitutionCatalogue.prefix5 SubstitutionCatalogue.prefix4 SubstitutionCatalogue.prefix3
    SubstitutionCatalogue.prefix2 SubstitutionCatalogue.prefix1 SubstitutionCatalogue.binder
    SubstitutionCatalogue.exposure_count SubstitutionCatalogue.length
    SubstitutionCatalogue.is_type_body SubstitutionCatalogue.product_rank] in h.
  take_argument h A xs1 hA. take_argument h B xs2 hB. take_argument h C xs3 hC.
  take_argument h f xs4 hf. take_argument h g xs5 hg. take_argument h x xs6 hx.
  exists (code_apps (application (application C x) (application g x)) xs6). split.
  - apply (carguments_apply_code (substitution_type_body c hC hg hx) h).
  - apply (applications_strict xs6). apply s8_strict.
Qed.

Theorem neutral_shortening {n} {Gamma : Ctx nat n} l xs r :
  CatalogueShapes.expected_neutral_tail l <> None ->
  CArguments Gamma (lift_closed (CatalogueHilbert.declared_type l)) xs (𝓤 r) ->
  Shortening Gamma l xs r.
Proof.
  destruct l as [p|i|k|s];
    [destruct p | destruct i | destruct k | destruct s as [p a b c d]; destruct p];
    cbn [CatalogueShapes.expected_neutral_tail]; intros hn ha;
    try (exfalso; apply hn; reflexivity);
    first [eapply i1_shortening | eapply i4_shortening | eapply k1_shortening |
      eapply k6_shortening | eapply p6_shortening | eapply s1_shortening |
      eapply s8_shortening]; exact ha.
Qed.

Print Assumptions next_argument.
Print Assumptions i1_shortening.
Print Assumptions i4_shortening.
Print Assumptions k1_shortening.
Print Assumptions k6_shortening.
Print Assumptions p6_shortening.
Print Assumptions s1_shortening.
Print Assumptions s8_shortening.
Print Assumptions neutral_shortening.
End HilbertNeutralSpines.
