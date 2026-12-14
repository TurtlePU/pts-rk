{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalAtomsProofs where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CatalogueBasis as Basis
import CombinatoryPrefixReannotation as Prefix
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedBracketProofs as Proof
import CombinatoryCanonicalAtoms as Template
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
import DependentStrongImages as S
import NativeCombinators as Native
import NativeIdentityCatalogue as Identity
import NativeCatalogueAtoms as Catalogue
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

function-strong : (Γ : C.Context n) (a : Nat) (D : T.Code n) (t : T.Code (suc n))
  → S.Strong (Raw.erase D) → S.Strong (Raw.erase t)
  → S.Strong (Raw.erase (C.compile-fixed Γ a D t))
function-strong Γ a D t nD nt = S.function (Proof.compiles-to-image A.classifier-program Γ a D t) nD nt

product-strong : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (t : T.Code (suc n))
  → S.Strong (Raw.erase D) → S.Strong (Raw.erase t)
  → S.Strong (Raw.erase (Template.product Γ a b D t))
product-strong Γ a b D t nD nt = S.product a b
  (Proof.compiles-to-image A.classifier-program Γ a D t) nD nt

-- Prove the finite templates once against an unknown builder, then give
-- the actual compiler instance below. This avoids exponential unfolding of
-- irrelevant annotation payloads while checking normality certificates.
record Builder : Set where
  field
    build : Template.FunctionBuilder
    make-product : Template.ProductBuilder
    normal : (Γ : C.Context n) (a : Nat) (D : T.Code n) (t : T.Code (suc n))
      → S.Strong (Raw.erase D) → S.Strong (Raw.erase t)
      → S.Strong (Raw.erase (build Γ a D t))
    readback : (Γ : C.Context n) (a : Nat) (D : T.Code n) (t : T.Code (suc n))
      (nD : S.Strong (Raw.erase D)) (nt : S.Strong (Raw.erase t))
      → S.readback (normal Γ a D t nD nt) ≡ R.lam (S.readback nD) (S.readback nt)

    product-normal : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (t : T.Code (suc n))
      → S.Strong (Raw.erase D) → S.Strong (Raw.erase t)
      → S.Strong (Raw.erase (make-product Γ a b D t))
    product-readback : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (t : T.Code (suc n))
      (nD : S.Strong (Raw.erase D)) (nt : S.Strong (Raw.erase t))
      → S.readback (product-normal Γ a b D t nD nt) ≡ R.pi (S.readback nD) (S.readback nt)

actual : Builder
actual = record { build = C.compile-fixed ; make-product = Template.product
  ; normal = function-strong ; readback = λ _ _ _ _ _ _ → refl
  ; product-normal = product-strong ; product-readback = λ _ _ _ _ _ _ _ → refl }

module Built (builder : Builder) where
  open Builder builder
  private module Codes = Template.WithBuilder build make-product

  module IdentityImage (a : Nat) where
    private module Tpl = Codes.Identity a
    body-strong : S.Strong (Raw.erase Tpl.body)
    body-strong = normal Tpl.Γ₁ a (T.var fzero) (T.var fzero)
      (S.neutral (S.free fzero)) (S.neutral (S.free fzero))
    body-exact : S.readback body-strong ≡ R.lam (R.var fzero) (R.var fzero)
    body-exact = readback Tpl.Γ₁ a (T.var fzero) (T.var fzero) _ _
    strong : S.Strong (Raw.erase Tpl.code)
    strong = normal Template.empty zero (T.universe a) Tpl.body (S.universe a) body-strong
    exact : S.readback strong ≡ Identity.subject (Identity.I1 a)
    exact = readback Template.empty zero (T.universe a) Tpl.body _ _
      ∙ cong (R.lam (R.U a)) body-exact
    forward : R.Steps (I.expand (Raw.erase Tpl.code)) (Identity.subject (Identity.I1 a))
    forward = subst (R.Steps _) exact (S.readback-sound strong)

  module ConstantImage (a b : Nat) where
    private module Tpl = Codes.Constant a b
    body₃-strong : S.Strong (Raw.erase Tpl.body₃)
    body₃-strong = normal Tpl.Γ₃ b (T.var (fsuc fzero)) (T.var (fsuc fzero))
      (S.neutral (S.free (fsuc fzero))) (S.neutral (S.free (fsuc fzero)))
    body₃-exact : S.readback body₃-strong ≡ R.lam (R.var (fsuc fzero)) (R.var (fsuc fzero))
    body₃-exact = readback Tpl.Γ₃ b (T.var (fsuc fzero)) (T.var (fsuc fzero)) _ _
    body₂-strong : S.Strong (Raw.erase Tpl.body₂)
    body₂-strong = normal Tpl.Γ₂ a (T.var (fsuc fzero)) Tpl.body₃
      (S.neutral (S.free (fsuc fzero))) body₃-strong
    body₂-exact : S.readback body₂-strong ≡ R.lam (R.var (fsuc fzero))
      (R.lam (R.var (fsuc fzero)) (R.var (fsuc fzero)))
    body₂-exact = readback Tpl.Γ₂ a (T.var (fsuc fzero)) Tpl.body₃ _ _
      ∙ cong (R.lam (R.var (fsuc fzero))) body₃-exact
    body₁-strong : S.Strong (Raw.erase Tpl.body₁)
    body₁-strong = normal Tpl.Γ₁ zero (T.universe b) Tpl.body₂ (S.universe b) body₂-strong
    body₁-exact : S.readback body₁-strong ≡ R.lam (R.U b)
      (R.lam (R.var (fsuc fzero)) (R.lam (R.var (fsuc fzero)) (R.var (fsuc fzero))))
    body₁-exact = readback Tpl.Γ₁ zero (T.universe b) Tpl.body₂ _ _ ∙ cong (R.lam (R.U b)) body₂-exact
    strong : S.Strong (Raw.erase Tpl.code)
    strong = normal Template.empty zero (T.universe a) Tpl.body₁ (S.universe a) body₁-strong
    exact : S.readback strong ≡ Native.K a b
    exact = readback Template.empty zero (T.universe a) Tpl.body₁ _ _ ∙ cong (R.lam (R.U a)) body₁-exact
    forward : R.Steps (I.expand (Raw.erase Tpl.code)) (Native.K a b)
    forward = subst (R.Steps _) exact (S.readback-sound strong)
  module SortProductImage (a b : Nat) where
    private module Tpl = Codes.SortProduct a b
    body-strong : S.Strong (Raw.erase Tpl.body)
    body-strong = product-normal Tpl.Γ₁ a zero (T.var fzero) (T.universe b)
      (S.neutral (S.free fzero)) (S.universe b)
    strong : S.Strong (Raw.erase Tpl.code)
    strong = normal Template.empty zero (T.universe a) Tpl.body (S.universe a) body-strong
    exact : S.readback strong ≡ Identity.subject (Identity.I6 a b)
    exact = readback Template.empty zero (T.universe a) Tpl.body _ _
      ∙ cong (R.lam (R.U a)) (product-readback Tpl.Γ₁ a zero (T.var fzero) (T.universe b) _ _)
    forward : R.Steps (I.expand (Raw.erase Tpl.code)) (Identity.subject (Identity.I6 a b))
    forward = subst (R.Steps _) exact (S.readback-sound strong)

  module SortLambdaImage (a b : Nat) where
    private module Tpl = Codes.SortLambda a b
    body-strong : S.Strong (Raw.erase Tpl.body)
    body-strong = normal Tpl.Γ₁ a (T.var fzero) (T.universe b)
      (S.neutral (S.free fzero)) (S.universe b)
    strong : S.Strong (Raw.erase Tpl.code)
    strong = normal Template.empty zero (T.universe a) Tpl.body (S.universe a) body-strong
    exact : S.readback strong ≡ Identity.subject (Identity.I7 a b)
    exact = readback Template.empty zero (T.universe a) Tpl.body _ _
      ∙ cong (R.lam (R.U a)) (readback Tpl.Γ₁ a (T.var fzero) (T.universe b) _ _)
    forward : R.Steps (I.expand (Raw.erase Tpl.code)) (Identity.subject (Identity.I7 a b))
    forward = subst (R.Steps _) exact (S.readback-sound strong)

  module ProductFamilyImage (a b c : Nat) where
    private module Tpl = Codes.ProductFamily a b c
    F-strong : S.Strong (Raw.erase Tpl.F)
    F-strong = product-normal Tpl.Γ₁ a zero (T.var fzero) (T.universe b)
      (S.neutral (S.free fzero)) (S.universe b)
    body-strong : S.Strong (Raw.erase Tpl.body)
    body-strong = product-normal Tpl.Γ₁ (suc a) zero Tpl.F (T.universe c) F-strong (S.universe c)
    body-exact : S.readback body-strong ≡ R.pi (R.pi (R.var fzero) (R.U b)) (R.U c)
    body-exact = product-readback Tpl.Γ₁ (suc a) zero Tpl.F (T.universe c) _ _
      ∙ cong (λ F → R.pi F (R.U c)) (product-readback Tpl.Γ₁ a zero (T.var fzero) (T.universe b) _ _)
    strong : S.Strong (Raw.erase Tpl.code)
    strong = normal Template.empty zero (T.universe a) Tpl.body (S.universe a) body-strong
    exact : S.readback strong ≡ Catalogue.P3 a b c
    exact = readback Template.empty zero (T.universe a) Tpl.body _ _ ∙ cong (R.lam (R.U a)) body-exact
    forward : R.Steps (I.expand (Raw.erase Tpl.code)) (Catalogue.P3 a b c)
    forward = subst (R.Steps _) exact (S.readback-sound strong)

  module ProductImage (a b : Nat) where
    private module Tpl = Codes.Product a b
    F-strong : S.Strong (Raw.erase Tpl.F)
    F-strong = product-normal Tpl.Γ₁ a zero (T.var fzero) (T.universe b)
      (S.neutral (S.free fzero)) (S.universe b)
    E-strong : S.Strong (Raw.erase Tpl.E)
    E-strong = S.neutral (S.application (S.free (fsuc fzero)) (S.neutral (S.free fzero)))
    body₂-strong : S.Strong (Raw.erase Tpl.body₂)
    body₂-strong = product-normal Tpl.Γ₂ a b Tpl.D Tpl.E (S.neutral (S.free (fsuc fzero))) E-strong
    body₁-strong : S.Strong (Raw.erase Tpl.body₁)
    body₁-strong = normal Tpl.Γ₁ (suc a) Tpl.F Tpl.body₂ F-strong body₂-strong
    body₁-exact : S.readback body₁-strong ≡ R.lam (R.pi (R.var fzero) (R.U b))
      (R.pi (R.var (fsuc fzero)) (R.app (R.var (fsuc fzero)) (R.var fzero)))
    body₁-exact = readback Tpl.Γ₁ (suc a) Tpl.F Tpl.body₂ _ _ ∙ cong₂ R.lam
      (product-readback Tpl.Γ₁ a zero (T.var fzero) (T.universe b) _ _)
      (product-readback Tpl.Γ₂ a b Tpl.D Tpl.E _ _)
    strong : S.Strong (Raw.erase Tpl.code)
    strong = normal Template.empty zero (T.universe a) Tpl.body₁ (S.universe a) body₁-strong
    exact : S.readback strong ≡ Native.P a b
    exact = readback Template.empty zero (T.universe a) Tpl.body₁ _ _ ∙ cong (R.lam (R.U a)) body₁-exact
    forward : R.Steps (I.expand (Raw.erase Tpl.code)) (Native.P a b)
    forward = subst (R.Steps _) exact (S.readback-sound strong)

  module DistributionImage (a b c : Nat) where
    private module Tpl = Codes.Distribution a b c
    private
      v0 : ∀ {n} → T.Code (suc n)
      v0 = T.var fzero
      v1 : ∀ {n} → T.Code (suc (suc n))
      v1 = T.var (fsuc fzero)
      v2 : ∀ {n} → T.Code (suc (suc (suc n)))
      v2 = T.var (fsuc (fsuc fzero))
      v3 : ∀ {n} → T.Code (suc (suc (suc (suc n))))
      v3 = T.var (fsuc (fsuc (fsuc fzero)))
      v4 : ∀ {n} → T.Code (suc (suc (suc (suc (suc n)))))
      v4 = T.var (fsuc (fsuc (fsuc (fsuc fzero))))
      q0 : ∀ {n} → S.Strong (Raw.erase (v0 {n}))
      q0 = S.neutral (S.free fzero)
      q1 : ∀ {n} → S.Strong (Raw.erase (v1 {n}))
      q1 = S.neutral (S.free (fsuc fzero))
      q2 : ∀ {n} → S.Strong (Raw.erase (v2 {n}))
      q2 = S.neutral (S.free (fsuc (fsuc fzero)))
      q3 : ∀ {n} → S.Strong (Raw.erase (v3 {n}))
      q3 = S.neutral (S.free (fsuc (fsuc (fsuc fzero))))
      q4 : ∀ {n} → S.Strong (Raw.erase (v4 {n}))
      q4 = S.neutral (S.free (fsuc (fsuc (fsuc (fsuc fzero)))))
      nv0 : ∀ {n} → R.Raw Nat (suc n)
      nv0 = R.var fzero
      nv1 : ∀ {n} → R.Raw Nat (suc (suc n))
      nv1 = R.var (fsuc fzero)
      nv2 : ∀ {n} → R.Raw Nat (suc (suc (suc n)))
      nv2 = R.var (fsuc (fsuc fzero))
      nv3 : ∀ {n} → R.Raw Nat (suc (suc (suc (suc n))))
      nv3 = R.var (fsuc (fsuc (fsuc fzero)))
      nv4 : ∀ {n} → R.Raw Nat (suc (suc (suc (suc (suc n)))))
      nv4 = R.var (fsuc (fsuc (fsuc (fsuc fzero))))

    Btype-strong : S.Strong (Raw.erase Tpl.Btype)
    Btype-strong = product-normal Tpl.Γ₁ a zero v0 (T.universe b) q0 (S.universe b)
    Btype-exact : S.readback Btype-strong ≡ R.pi nv0 (R.U b)
    Btype-exact = product-readback Tpl.Γ₁ a zero v0 (T.universe b) _ _
    BxC-strong : S.Strong (Raw.erase Tpl.BxC)
    BxC-strong = S.neutral (S.application (S.free (fsuc fzero)) q0)
    Cbody-strong : S.Strong (Raw.erase Tpl.Cbody)
    Cbody-strong = product-normal Tpl.ΓBx b zero Tpl.BxC (T.universe c) BxC-strong (S.universe c)
    Cbody-exact : S.readback Cbody-strong ≡ R.pi (R.app nv1 nv0) (R.U c)
    Cbody-exact = product-readback Tpl.ΓBx b zero Tpl.BxC (T.universe c) _ _
    Ctype-strong : S.Strong (Raw.erase Tpl.Ctype)
    Ctype-strong = product-normal Tpl.Γ₂ a (suc b) v1 Tpl.Cbody q1 Cbody-strong
    Ctype-exact : S.readback Ctype-strong ≡ R.pi nv1 (R.pi (R.app nv1 nv0) (R.U c))
    Ctype-exact = product-readback Tpl.Γ₂ a (suc b) v1 Tpl.Cbody _ _ ∙ cong (R.pi nv1) Cbody-exact
    BxF-strong : S.Strong (Raw.erase Tpl.BxF)
    BxF-strong = S.neutral (S.application (S.free (fsuc (fsuc fzero))) q0)
    CxyF-strong : S.Strong (Raw.erase Tpl.CxyF)
    CxyF-strong = S.neutral (S.application (S.application (S.free (fsuc (fsuc fzero))) q1) q0)
    Fbody-strong : S.Strong (Raw.erase Tpl.Fbody)
    Fbody-strong = product-normal Tpl.ΓFx b c Tpl.BxF Tpl.CxyF BxF-strong CxyF-strong
    Fbody-exact : S.readback Fbody-strong ≡ R.pi (R.app nv2 nv0) (R.app (R.app nv2 nv1) nv0)
    Fbody-exact = product-readback Tpl.ΓFx b c Tpl.BxF Tpl.CxyF _ _
    Ftype-strong : S.Strong (Raw.erase Tpl.Ftype)
    Ftype-strong = product-normal Tpl.Γ₃ a (max (suc b) c) v2 Tpl.Fbody q2 Fbody-strong
    Ftype-exact : S.readback Ftype-strong ≡ R.pi nv2 (R.pi (R.app nv2 nv0) (R.app (R.app nv2 nv1) nv0))
    Ftype-exact = product-readback Tpl.Γ₃ a (max (suc b) c) v2 Tpl.Fbody _ _ ∙ cong (R.pi nv2) Fbody-exact
    BxG-strong : S.Strong (Raw.erase Tpl.BxG)
    BxG-strong = S.neutral (S.application (S.free (fsuc (fsuc (fsuc fzero)))) q0)
    Gtype-strong : S.Strong (Raw.erase Tpl.Gtype)
    Gtype-strong = product-normal Tpl.Γ₄ a b v3 Tpl.BxG q3 BxG-strong
    Gtype-exact : S.readback Gtype-strong ≡ R.pi nv3 (R.app nv3 nv0)
    Gtype-exact = product-readback Tpl.Γ₄ a b v3 Tpl.BxG _ _
    body-strong : S.Strong (Raw.erase Tpl.body)
    body-strong = S.neutral (S.application (S.application (S.free (fsuc (fsuc fzero))) q0)
      (S.neutral (S.application (S.free (fsuc fzero)) q0)))
    body₅-strong : S.Strong (Raw.erase Tpl.body₅)
    body₅-strong = normal Tpl.Γ₅ a v4 Tpl.body q4 body-strong
    body₅-exact : S.readback body₅-strong ≡ R.lam nv4 (R.app (R.app nv2 nv0) (R.app nv1 nv0))
    body₅-exact = readback Tpl.Γ₅ a v4 Tpl.body _ _
    body₄-strong : S.Strong (Raw.erase Tpl.body₄)
    body₄-strong = normal Tpl.Γ₄ (max (suc a) b) Tpl.Gtype Tpl.body₅ Gtype-strong body₅-strong
    body₄-exact : S.readback body₄-strong ≡ R.lam (R.pi nv3 (R.app nv3 nv0))
      (R.lam nv4 (R.app (R.app nv2 nv0) (R.app nv1 nv0)))
    body₄-exact = readback Tpl.Γ₄ (max (suc a) b) Tpl.Gtype Tpl.body₅ _ _
      ∙ cong₂ R.lam Gtype-exact body₅-exact
    body₃-strong : S.Strong (Raw.erase Tpl.body₃)
    body₃-strong = normal Tpl.Γ₃ (max (suc a) (max (suc b) c)) Tpl.Ftype Tpl.body₄ Ftype-strong body₄-strong
    body₃-exact : S.readback body₃-strong ≡ R.lam
      (R.pi nv2 (R.pi (R.app nv2 nv0) (R.app (R.app nv2 nv1) nv0)))
      (R.lam (R.pi nv3 (R.app nv3 nv0)) (R.lam nv4 (R.app (R.app nv2 nv0) (R.app nv1 nv0))))
    body₃-exact = readback Tpl.Γ₃ (max (suc a) (max (suc b) c)) Tpl.Ftype Tpl.body₄ _ _
      ∙ cong₂ R.lam Ftype-exact body₄-exact
    body₂-strong : S.Strong (Raw.erase Tpl.body₂)
    body₂-strong = normal Tpl.Γ₂ (max (suc a) (suc b)) Tpl.Ctype Tpl.body₃ Ctype-strong body₃-strong
    body₂-exact : S.readback body₂-strong ≡ R.lam (R.pi nv1 (R.pi (R.app nv1 nv0) (R.U c)))
      (R.lam (R.pi nv2 (R.pi (R.app nv2 nv0) (R.app (R.app nv2 nv1) nv0)))
      (R.lam (R.pi nv3 (R.app nv3 nv0)) (R.lam nv4 (R.app (R.app nv2 nv0) (R.app nv1 nv0)))))
    body₂-exact = readback Tpl.Γ₂ (max (suc a) (suc b)) Tpl.Ctype Tpl.body₃ _ _
      ∙ cong₂ R.lam Ctype-exact body₃-exact
    body₁-strong : S.Strong (Raw.erase Tpl.body₁)
    body₁-strong = normal Tpl.Γ₁ (suc a) Tpl.Btype Tpl.body₂ Btype-strong body₂-strong
    body₁-exact : S.readback body₁-strong ≡ R.lam (R.pi nv0 (R.U b))
      (R.lam (R.pi nv1 (R.pi (R.app nv1 nv0) (R.U c)))
      (R.lam (R.pi nv2 (R.pi (R.app nv2 nv0) (R.app (R.app nv2 nv1) nv0)))
      (R.lam (R.pi nv3 (R.app nv3 nv0)) (R.lam nv4 (R.app (R.app nv2 nv0) (R.app nv1 nv0))))))
    body₁-exact = readback Tpl.Γ₁ (suc a) Tpl.Btype Tpl.body₂ _ _ ∙ cong₂ R.lam Btype-exact body₂-exact
    strong : S.Strong (Raw.erase Tpl.code)
    strong = normal Template.empty zero (T.universe a) Tpl.body₁ (S.universe a) body₁-strong
    exact : S.readback strong ≡ Native.S a b c
    exact = readback Template.empty zero (T.universe a) Tpl.body₁ _ _ ∙ cong (R.lam (R.U a)) body₁-exact
    forward : R.Steps (I.expand (Raw.erase Tpl.code)) (Native.S a b c)
    forward = subst (R.Steps _) exact (S.readback-sound strong)

  basis-strong : (h : Basis.Atom) → S.Strong (Raw.erase (Codes.basis h))
  basis-strong (Basis.K a b) = ConstantImage.strong a b
  basis-strong (Basis.P a b) = ProductImage.strong a b
  basis-strong (Basis.S a b c) = DistributionImage.strong a b c
  basis-strong (Basis.I1 a) = IdentityImage.strong a
  basis-strong (Basis.I6 a b) = SortProductImage.strong a b
  basis-strong (Basis.I7 a b) = SortLambdaImage.strong a b
  basis-strong (Basis.P3 a b c) = ProductFamilyImage.strong a b c

  basis-forward : (h : Basis.Atom) → R.Steps (I.expand (Raw.erase (Codes.basis h)))
    (I.expand (Raw.atom-code (Prefix.label (Prefix.original h))))
  basis-forward (Basis.K a b) = ConstantImage.forward a b
  basis-forward (Basis.P a b) = ProductImage.forward a b
  basis-forward (Basis.S a b c) = DistributionImage.forward a b c
  basis-forward (Basis.I1 a) = IdentityImage.forward a
  basis-forward (Basis.I6 a b) = SortProductImage.forward a b
  basis-forward (Basis.I7 a b) = SortLambdaImage.forward a b
  basis-forward (Basis.P3 a b c) = ProductFamilyImage.forward a b c

-- Inferred certificate types avoid eagerly expanding the generated trees.
I1-strong = Built.IdentityImage.strong actual
K-strong = Built.ConstantImage.strong actual
I6-strong = Built.SortProductImage.strong actual
I7-strong = Built.SortLambdaImage.strong actual
P3-strong = Built.ProductFamilyImage.strong actual
P-strong = Built.ProductImage.strong actual
I1-forward = Built.IdentityImage.forward actual
K-forward = Built.ConstantImage.forward actual
I6-forward = Built.SortProductImage.forward actual
I7-forward = Built.SortLambdaImage.forward actual
P3-forward = Built.ProductFamilyImage.forward actual
P-forward = Built.ProductImage.forward actual

S-strong = Built.DistributionImage.strong actual
S-forward = Built.DistributionImage.forward actual

basis-strong = Built.basis-strong actual
basis-forward = Built.basis-forward actual
