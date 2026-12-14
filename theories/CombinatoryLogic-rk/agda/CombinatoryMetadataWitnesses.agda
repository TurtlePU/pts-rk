{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataWitnesses where

-- Proper metadata is independent of the chosen canonical-grammar witness.
-- The proof follows literal image views; no native equality is reflected to
-- source equality, and no original Typ is inferred by subject expansion.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Maybe using (just; just-inj)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryCanonicalParser as Parser
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as Views
import NativeTyping as Native
import BoundedReduction as R
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

same-read : {Δ Θ : C.Context n} {t u : T.Code n}
  (p : Canon.Canonical Δ t) (q : Canon.Canonical Θ u) → t ≡ u → Meta.read p ≡ Meta.read q
same-read p q e = just-inj _ _ (sym (Parser.correct (Canon.normal p))
  ∙ cong Parser.parse e ∙ Parser.correct (Canon.normal q))

private
  Parts : Native.Term n → Native.Term n → Set
  Parts (R.U i) (R.U j) = i ≡ j
  Parts (R.var i) (R.var j) = i ≡ j
  Parts (R.pi A b) (R.pi A′ b′) = (A ≡ A′) × (b ≡ b′)
  Parts (R.lam A b) (R.lam A′ b′) = (A ≡ A′) × (b ≡ b′)
  Parts (R.app f x) (R.app g y) = (f ≡ g) × (x ≡ y)
  Parts _ _ = ⊥
  parts-refl : (t : Native.Term n) → Parts t t
  parts-refl (R.U i) = refl
  parts-refl (R.var i) = refl
  parts-refl (R.pi A b) = refl , refl
  parts-refl (R.lam A b) = refl , refl
  parts-refl (R.app f x) = refl , refl
  parts : {t u : Native.Term n} → t ≡ u → Parts t u
  parts {t = t} e = subst (Parts t) e (parts-refl t)


  domain family head argument : T.Code n → T.Code n
  domain (T.application a b D E f x) = D
  domain t = t
  family (T.application a b D E f x) = E
  family t = t
  head (T.application a b D E f x) = f
  head t = t
  argument (T.application a b D E f x) = x
  argument t = t

  rank₁ rank₂ : T.Code n → Nat
  rank₁ (T.application a b D E f x) = a
  rank₁ t = 0
  rank₂ (T.application a b D E f x) = b
  rank₂ t = 0

mutual
  proper : {Γ : Native.Context n} {Δ Θ : C.Context n} {t u : T.Code n}
    (p : Canon.Canonical Δ t) (q : Canon.Canonical Θ u)
    → t ≡ u → Meta.Proper Γ p → Meta.Proper Γ q
  proper (Canon.universe i) (Canon.universe j) e hp = tt
  proper (Canon.neutral p) (Canon.neutral q) e hp = neutral-proper p q e hp
  proper p@(Canon.universe i) q@(Canon.neutral (Canon.free j′)) e hp = rec (parts (same-read p q e))
  proper p@(Canon.universe i) q@(Canon.neutral (Canon.application a′ b′ D′ body′ nD′ nb′ nf′ nx′)) e hp = rec (parts (same-read p q e))
  proper p@(Canon.universe i) q@(Canon.function a′ D′ body′ nD′ nb′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.universe i) q@(Canon.product a′ b′ D′ body′ nD′ nb′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.neutral (Canon.free j)) q@(Canon.universe i′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.neutral (Canon.free j)) q@(Canon.function a′ D′ body′ nD′ nb′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.neutral (Canon.free j)) q@(Canon.product a′ b′ D′ body′ nD′ nb′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.neutral (Canon.application a b D body nD nb nf nx)) q@(Canon.universe i′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.neutral (Canon.application a b D body nD nb nf nx)) q@(Canon.function a′ D′ body′ nD′ nb′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.neutral (Canon.application a b D body nD nb nf nx)) q@(Canon.product a′ b′ D′ body′ nD′ nb′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.function a D body nD nb) q@(Canon.universe i′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.function a D body nD nb) q@(Canon.neutral (Canon.free j′)) e hp = rec (parts (same-read p q e))
  proper p@(Canon.function a D body nD nb) q@(Canon.neutral (Canon.application a′ b′ D′ body′ nD′ nb′ nf′ nx′)) e hp = rec (parts (same-read p q e))
  proper p@(Canon.function a D body nD nb) q@(Canon.product a′ b′ D′ body′ nD′ nb′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.product a b D body nD nb) q@(Canon.universe i′) e hp = rec (parts (same-read p q e))
  proper p@(Canon.product a b D body nD nb) q@(Canon.neutral (Canon.free j′)) e hp = rec (parts (same-read p q e))
  proper p@(Canon.product a b D body nD nb) q@(Canon.neutral (Canon.application a′ b′ D′ body′ nD′ nb′ nf′ nx′)) e hp = rec (parts (same-read p q e))
  proper p@(Canon.product a b D body nD nb) q@(Canon.function a′ D′ body′ nD′ nb′) e hp = rec (parts (same-read p q e))
  proper {Γ = Γ} {Δ} {Θ} (Canon.function a D body nD nb) (Canon.function a′ D′ body′ nD′ nb′) e (hD , pD , pb) =
    subst2 (Native.Typ Γ) rd (cong R.U ra) hD , proper nD nD′ de pD ,
    proper nb nb′ be (subst (λ Ξ → Meta.Proper Ξ nb) context pb)
    where
    view = just-inj _ _ (sym (Views.function-compile A.classifier-program Δ a D body)
      ∙ cong H.function-view e ∙ Views.function-compile A.classifier-program Θ a′ D′ body′)
    ra = cong H.Function.rank view
    de = cong H.Function.domain view
    be = cong H.Function.body view
    rd = same-read nD nD′ de
    context = cong (Native.extend Γ) rd
  proper {Γ = Γ} {Δ} {Θ} (Canon.product a b D body nD nb) (Canon.product a′ b′ D′ body′ nD′ nb′) e (hD , hb , pD , pb) =
    subst2 (Native.Typ Γ) rd (cong R.U ra) hD ,
    subst2 (Native.Typ (Native.extend Γ (Meta.read nD′))) rb (cong R.U rb-rank)
      (subst (λ Ξ → Native.Typ Ξ (Meta.read nb) (R.U b)) context hb) ,
    proper nD nD′ de pD , proper nb nb′ be (subst (λ Ξ → Meta.Proper Ξ nb) context pb)
    where
    view = just-inj _ _ (sym (Views.product-product Δ a b D body)
      ∙ cong H.product-view e ∙ Views.product-product Θ a′ b′ D′ body′)
    ra = cong H.Product.domain-rank view
    rb-rank = cong H.Product.family-rank view
    de = cong H.Product.domain view
    be = cong H.Product.body view
    rd = same-read nD nD′ de
    rb = same-read nb nb′ be
    context = cong (Native.extend Γ) rd

  neutral-proper : {Γ : Native.Context n} {Δ Θ : C.Context n} {t u : T.Code n}
    (p : Canon.Neutral Δ t) (q : Canon.Neutral Θ u)
    → t ≡ u → Meta.ProperNeutral Γ p → Meta.ProperNeutral Γ q
  neutral-proper (Canon.free i) (Canon.free j) e hp = tt
  neutral-proper p@(Canon.free i) q@(Canon.application a b D body nD nb nf nx) e hp =
    rec (parts (same-read (Canon.neutral p) (Canon.neutral q) e))
  neutral-proper p@(Canon.application a b D body nD nb nf nx) q@(Canon.free j) e hp =
    rec (parts (same-read (Canon.neutral p) (Canon.neutral q) e))
  neutral-proper {Γ = Γ} {Δ} {Θ}
    (Canon.application a b D body nD nb nf nx) (Canon.application a′ b′ D′ body′ nD′ nb′ nf′ nx′) e
    (hD , hb , hf , hx , pD , pb , pf , px) =
    subst2 (Native.Typ Γ) rd (cong R.U ra) hD ,
    subst2 (Native.Typ (Native.extend Γ (Meta.read nD′))) rb (cong R.U rb-rank)
      (subst (λ Ξ → Native.Typ Ξ (Meta.read nb) (R.U b)) context hb) ,
    subst2 (Native.Typ Γ) rf (cong₂ R.pi rd rb) hf ,
    subst2 (Native.Typ Γ) rx rd hx ,
    proper nD nD′ de pD , proper nb nb′ be (subst (λ Ξ → Meta.Proper Ξ nb) context pb) ,
    neutral-proper nf nf′ fe pf , proper nx nx′ xe px
    where
    ra = cong rank₁ e
    rb-rank = cong rank₂ e
    de = cong domain e
    fe = cong head e
    xe = cong argument e
    view = just-inj _ _ (sym (Views.function-compile A.classifier-program Δ a D body)
      ∙ cong H.function-view (cong family e) ∙ Views.function-compile A.classifier-program Θ a′ D′ body′)
    be = cong H.Function.body view
    rd = same-read nD nD′ de
    rb = same-read nb nb′ be
    rf = same-read (Canon.neutral nf) (Canon.neutral nf′) fe
    rx = same-read nx nx′ xe
    context = cong (Native.extend Γ) rd
