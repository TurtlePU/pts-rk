{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalTemplateInputs where

-- The finite templates satisfy the stronger ANNOTATED parser invariant, not
-- merely erased Strong. Prove against an unknown source builder first, then
-- instantiate the actual annotated compiler; no native term is computed here.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CatalogueBasis as Basis
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Template
import CombinatoryCanonicalInputs as Can
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

record Builder : Set where
  field
    build : Template.FunctionBuilder
    make-product : Template.ProductBuilder
    normal : (Γ : C.Context n) (a : Nat) (D : T.Code n) (t : T.Code (suc n))
      → Can.Normal D → Can.Normal t → Can.Normal (build Γ a D t)
    product-normal : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (t : T.Code (suc n))
      → Can.Normal D → Can.Normal t → Can.Normal (make-product Γ a b D t)

actual : Builder
actual = record { build = C.compile-fixed ; make-product = Template.product
  ; normal = Can.compile ; product-normal = Can.make-product }

module Built (builder : Builder) where
  open Builder builder
  private module Codes = Template.WithBuilder build make-product

  module IdentityImage (a : Nat) where
    private module Tpl = Codes.Identity a
    body-strong : Can.Normal Tpl.body
    body-strong = normal Tpl.Γ₁ a (T.var fzero) (T.var fzero)
      (Can.neutral (Can.free fzero)) (Can.neutral (Can.free fzero))
    strong : Can.Normal Tpl.code
    strong = normal Template.empty zero (T.universe a) Tpl.body (Can.universe a) body-strong
  module ConstantImage (a b : Nat) where
    private module Tpl = Codes.Constant a b
    body₃-strong : Can.Normal Tpl.body₃
    body₃-strong = normal Tpl.Γ₃ b (T.var (fsuc fzero)) (T.var (fsuc fzero))
      (Can.neutral (Can.free (fsuc fzero))) (Can.neutral (Can.free (fsuc fzero)))
    body₂-strong : Can.Normal Tpl.body₂
    body₂-strong = normal Tpl.Γ₂ a (T.var (fsuc fzero)) Tpl.body₃
      (Can.neutral (Can.free (fsuc fzero))) body₃-strong
    body₁-strong : Can.Normal Tpl.body₁
    body₁-strong = normal Tpl.Γ₁ zero (T.universe b) Tpl.body₂ (Can.universe b) body₂-strong
    strong : Can.Normal Tpl.code
    strong = normal Template.empty zero (T.universe a) Tpl.body₁ (Can.universe a) body₁-strong
  module SortProductImage (a b : Nat) where
    private module Tpl = Codes.SortProduct a b
    body-strong : Can.Normal Tpl.body
    body-strong = product-normal Tpl.Γ₁ a zero (T.var fzero) (T.universe b)
      (Can.neutral (Can.free fzero)) (Can.universe b)
    strong : Can.Normal Tpl.code
    strong = normal Template.empty zero (T.universe a) Tpl.body (Can.universe a) body-strong
  module SortLambdaImage (a b : Nat) where
    private module Tpl = Codes.SortLambda a b
    body-strong : Can.Normal Tpl.body
    body-strong = normal Tpl.Γ₁ a (T.var fzero) (T.universe b)
      (Can.neutral (Can.free fzero)) (Can.universe b)
    strong : Can.Normal Tpl.code
    strong = normal Template.empty zero (T.universe a) Tpl.body (Can.universe a) body-strong
  module ProductFamilyImage (a b c : Nat) where
    private module Tpl = Codes.ProductFamily a b c
    F-strong : Can.Normal Tpl.F
    F-strong = product-normal Tpl.Γ₁ a zero (T.var fzero) (T.universe b)
      (Can.neutral (Can.free fzero)) (Can.universe b)
    body-strong : Can.Normal Tpl.body
    body-strong = product-normal Tpl.Γ₁ (suc a) zero Tpl.F (T.universe c) F-strong (Can.universe c)
    strong : Can.Normal Tpl.code
    strong = normal Template.empty zero (T.universe a) Tpl.body (Can.universe a) body-strong
  module ProductImage (a b : Nat) where
    private module Tpl = Codes.Product a b
    F-strong : Can.Normal Tpl.F
    F-strong = product-normal Tpl.Γ₁ a zero (T.var fzero) (T.universe b)
      (Can.neutral (Can.free fzero)) (Can.universe b)
    E-strong : Can.Normal Tpl.E
    E-strong = Can.neutral (Can.application (Can.free (fsuc fzero)) (Can.neutral (Can.free fzero)))
    body₂-strong : Can.Normal Tpl.body₂
    body₂-strong = product-normal Tpl.Γ₂ a b Tpl.D Tpl.E (Can.neutral (Can.free (fsuc fzero))) E-strong
    body₁-strong : Can.Normal Tpl.body₁
    body₁-strong = normal Tpl.Γ₁ (suc a) Tpl.F Tpl.body₂ F-strong body₂-strong
    strong : Can.Normal Tpl.code
    strong = normal Template.empty zero (T.universe a) Tpl.body₁ (Can.universe a) body₁-strong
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
      q0 : ∀ {n} → Can.Normal (v0 {n})
      q0 = Can.neutral (Can.free fzero)
      q1 : ∀ {n} → Can.Normal (v1 {n})
      q1 = Can.neutral (Can.free (fsuc fzero))
      q2 : ∀ {n} → Can.Normal (v2 {n})
      q2 = Can.neutral (Can.free (fsuc (fsuc fzero)))
      q3 : ∀ {n} → Can.Normal (v3 {n})
      q3 = Can.neutral (Can.free (fsuc (fsuc (fsuc fzero))))
      q4 : ∀ {n} → Can.Normal (v4 {n})
      q4 = Can.neutral (Can.free (fsuc (fsuc (fsuc (fsuc fzero)))))

    Btype-strong : Can.Normal Tpl.Btype
    Btype-strong = product-normal Tpl.Γ₁ a zero v0 (T.universe b) q0 (Can.universe b)
    BxC-strong : Can.Normal Tpl.BxC
    BxC-strong = Can.neutral (Can.application (Can.free (fsuc fzero)) q0)
    Cbody-strong : Can.Normal Tpl.Cbody
    Cbody-strong = product-normal Tpl.ΓBx b zero Tpl.BxC (T.universe c) BxC-strong (Can.universe c)
    Ctype-strong : Can.Normal Tpl.Ctype
    Ctype-strong = product-normal Tpl.Γ₂ a (suc b) v1 Tpl.Cbody q1 Cbody-strong
    BxF-strong : Can.Normal Tpl.BxF
    BxF-strong = Can.neutral (Can.application (Can.free (fsuc (fsuc fzero))) q0)
    CxyF-strong : Can.Normal Tpl.CxyF
    CxyF-strong = Can.neutral (Can.application (Can.application (Can.free (fsuc (fsuc fzero))) q1) q0)
    Fbody-strong : Can.Normal Tpl.Fbody
    Fbody-strong = product-normal Tpl.ΓFx b c Tpl.BxF Tpl.CxyF BxF-strong CxyF-strong
    Ftype-strong : Can.Normal Tpl.Ftype
    Ftype-strong = product-normal Tpl.Γ₃ a (max (suc b) c) v2 Tpl.Fbody q2 Fbody-strong
    BxG-strong : Can.Normal Tpl.BxG
    BxG-strong = Can.neutral (Can.application (Can.free (fsuc (fsuc (fsuc fzero)))) q0)
    Gtype-strong : Can.Normal Tpl.Gtype
    Gtype-strong = product-normal Tpl.Γ₄ a b v3 Tpl.BxG q3 BxG-strong
    body-strong : Can.Normal Tpl.body
    body-strong = Can.neutral (Can.application (Can.application (Can.free (fsuc (fsuc fzero))) q0)
      (Can.neutral (Can.application (Can.free (fsuc fzero)) q0)))
    body₅-strong : Can.Normal Tpl.body₅
    body₅-strong = normal Tpl.Γ₅ a v4 Tpl.body q4 body-strong
    body₄-strong : Can.Normal Tpl.body₄
    body₄-strong = normal Tpl.Γ₄ (max (suc a) b) Tpl.Gtype Tpl.body₅ Gtype-strong body₅-strong
    body₃-strong : Can.Normal Tpl.body₃
    body₃-strong = normal Tpl.Γ₃ (max (suc a) (max (suc b) c)) Tpl.Ftype Tpl.body₄ Ftype-strong body₄-strong
    body₂-strong : Can.Normal Tpl.body₂
    body₂-strong = normal Tpl.Γ₂ (max (suc a) (suc b)) Tpl.Ctype Tpl.body₃ Ctype-strong body₃-strong
    body₁-strong : Can.Normal Tpl.body₁
    body₁-strong = normal Tpl.Γ₁ (suc a) Tpl.Btype Tpl.body₂ Btype-strong body₂-strong
    strong : Can.Normal Tpl.code
    strong = normal Template.empty zero (T.universe a) Tpl.body₁ (Can.universe a) body₁-strong
  basis-strong : (h : Basis.Atom) → Can.Normal (Codes.basis h)
  basis-strong (Basis.K a b) = ConstantImage.strong a b
  basis-strong (Basis.P a b) = ProductImage.strong a b
  basis-strong (Basis.S a b c) = DistributionImage.strong a b c
  basis-strong (Basis.I1 a) = IdentityImage.strong a
  basis-strong (Basis.I6 a b) = SortProductImage.strong a b
  basis-strong (Basis.I7 a b) = SortLambdaImage.strong a b
  basis-strong (Basis.P3 a b c) = ProductFamilyImage.strong a b c


basis-normal = Built.basis-strong actual

import CatalogueStages as St
import CombinatoryCanonicalStages as Stage
import CombinatoryCanonicalCatalogue as Catalogue
open import Cubical.Data.Sigma.Base using (_×_)
open import FiniteSyntax using (Fin)
private variable k r : Nat

TelescopeNormal : {rs : St.Ranks k} → Stage.Telescope n rs r → Set
TelescopeNormal (Stage.end t) = Can.Normal t
TelescopeNormal (Stage.bind D ts) = Can.Normal D × TelescopeNormal ts

cut-normal : {rs : St.Ranks k} (ts : Stage.Telescope n rs r) → TelescopeNormal ts
  → (e : Fin (suc k)) (d : Nat) → TelescopeNormal (Stage.cut ts e d)
cut-normal {r = r} (Stage.end t) nt e d = St.fin-cases
  (λ e → TelescopeNormal (Stage.cut (Stage.end {r = r} t) e d)) e (Can.universe d) (λ ())
cut-normal {rs = a St.∷ rs} (Stage.bind D ts) (nD , nts) e d = St.fin-cases
  (λ e → TelescopeNormal (Stage.cut (Stage.bind {a = a} D ts) e d)) e (Can.universe d)
  (λ q → nD , cut-normal ts nts q d)

domain-normal : {rs : St.Ranks k} (ts : Stage.Telescope n rs r) → TelescopeNormal ts
  → (j : Fin k) → TelescopeNormal (Stage.domain-telescope ts j)
domain-normal (Stage.end t) nt ()
domain-normal {rs = a St.∷ rs} (Stage.bind D ts) (nD , nts) j = St.fin-cases
  (λ j → TelescopeNormal (Stage.domain-telescope (Stage.bind {a = a} D ts) j)) j nD
  (λ q → nD , domain-normal ts nts q)

module StageBuilt (builder : Builder) where
  open Builder builder
  private
    module Codes = Stage.WithBuilder build make-product
    module Atoms = Built builder

  term-normal : {rs : St.Ranks k} (Γ : C.Context n) (ts : Stage.Telescope n rs r)
    → TelescopeNormal ts → Can.Normal (Codes.term Γ ts)
  term-normal Γ (Stage.end t) nt = nt
  term-normal {r = r} {rs = a St.∷ rs} Γ (Stage.bind D ts) (nD , nts) =
    product-normal Γ a (St.product-rank rs r) D (Codes.term (Template.extend Γ a D) ts)
      nD (term-normal (Template.extend Γ a D) ts nts)

  exposed-normal : {rs : St.Ranks k} (Γ : C.Context n) (ts : Stage.Telescope n rs r)
    → TelescopeNormal ts → (e : Fin (suc k)) → Can.Normal (Codes.exposed Γ ts e)
  exposed-normal Γ (Stage.end t) nt e = nt
  exposed-normal {rs = a St.∷ rs} Γ (Stage.bind D ts) (nD , nts) e = St.fin-cases
    (λ e → Can.Normal (Codes.exposed Γ (Stage.bind {a = a} D ts) e)) e
    (term-normal Γ (Stage.bind {a = a} D ts) (nD , nts))
    (λ q → normal Γ a D (Codes.exposed (Template.extend Γ a D) ts q)
      nD (exposed-normal (Template.extend Γ a D) ts nts q))

  fixed-normal : (h : Basis.Atom) → TelescopeNormal (Codes.fixed h)
  fixed-normal (Basis.K a b) = Can.universe a , Can.universe b ,
    Can.neutral (Can.free (fsuc fzero)) , Can.neutral (Can.free (fsuc fzero)) ,
    Can.neutral (Can.free (fsuc (fsuc (fsuc fzero))))
  fixed-normal (Basis.P a b) = Can.universe a , Atoms.ProductImage.F-strong a b , Can.universe (max (suc a) b)
  fixed-normal (Basis.S a b c) = Can.universe a , D.Btype-strong , D.Ctype-strong , D.Ftype-strong , D.Gtype-strong ,
    Can.neutral (Can.free (fsuc (fsuc (fsuc (fsuc fzero))))) ,
    Can.neutral (Can.application (Can.application (Can.free (fsuc (fsuc (fsuc fzero)))) (Can.neutral (Can.free fzero)))
      (Can.neutral (Can.application (Can.free (fsuc fzero)) (Can.neutral (Can.free fzero)))))
    where module D = Atoms.DistributionImage a b c
  fixed-normal (Basis.I1 a) = Can.universe a , Can.neutral (Can.free fzero) , Can.neutral (Can.free (fsuc fzero))
  fixed-normal (Basis.I6 a b) = Can.universe a , Can.universe (suc a)
  fixed-normal (Basis.I7 a b) = Can.universe a , Can.neutral (Can.free fzero) , Can.universe zero
  fixed-normal (Basis.P3 a b c) = Can.universe a , Can.universe (suc (suc a))

  classifier-normal : (h : Basis.Atom) → Can.Normal (Codes.classifier h)
  classifier-normal h = term-normal Template.empty (Codes.fixed h) (fixed-normal h)

  stage-normal : (s : St.Scheme) → Can.Normal (Codes.stage s)
  stage-normal (St.full h e) = exposed-normal Template.empty (Codes.fixed h) (fixed-normal h) e
  stage-normal (St.sort-tail h k e d) = exposed-normal Template.empty (Stage.cut (Codes.fixed h) k d)
    (cut-normal (Codes.fixed h) (fixed-normal h) k d) e
  stage-normal (St.domain-prefix h j e) = exposed-normal Template.empty (Stage.domain-telescope (Codes.fixed h) j)
    (domain-normal (Codes.fixed h) (fixed-normal h) j) e

classifier-normal = StageBuilt.classifier-normal actual
stage-normal = StageBuilt.stage-normal actual

module CatalogueChecked
  (basis : Basis.Atom → T.Code zero) (classifier : Basis.Atom → T.Code zero) (stage : St.Scheme → T.Code zero)
  (nb : ∀ h → Can.Normal (basis h)) (nc : ∀ h → Can.Normal (classifier h)) (ns : ∀ s → Can.Normal (stage s)) where
  private module Codes = Catalogue.WithBuilders basis classifier stage

  normal : (h : A.CatalogueAtom) → Can.Normal (Codes.canonical h)
  normal (A.base (A.K a b)) = nb (Basis.K a b)
  normal (A.base (A.P a b)) = nb (Basis.P a b)
  normal (A.base (A.S a b c)) = nb (Basis.S a b c)
  normal (A.classifier h) = nc h
  normal (A.stage s) = ns s
  normal (A.I1 a) = nb (Basis.I1 a)
  normal (A.I6 a b) = nb (Basis.I6 a b)
  normal (A.I7 a b) = nb (Basis.I7 a b)
  normal (A.P3 a b c) = nb (Basis.P3 a b c)

catalogue-normal = CatalogueChecked.normal Template.basis Stage.classifier Stage.stage
  basis-normal classifier-normal stage-normal
