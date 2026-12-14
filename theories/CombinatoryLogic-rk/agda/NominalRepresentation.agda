{-# OPTIONS --cubical --safe --guardedness #-}
module NominalRepresentation where

-- Raw representation laws for the actual native operations. The source fold
-- supplies only its structural child interpretations and ordinary typing guards.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT
import CombinatoryAnnotatedCode as A
import CombinatoryRawBracket as Raw
import CombinatoryLiteralPatterns as Pattern
import CombinatoryLiteralPatternInterpretation as Embed
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryCanonicalCatalogueProofs as CatalogueProofs
import DependentBracketImages as Image
import NativeTyping as Native
import NativeAlgebra as Algebra
import NativeInversion as Inversion
import NativeConfluence as Confluence
import NativeCatalogueAtoms as Atoms
import NativeCatalogueTelescope as Telescope
import NativeSourceEquationLaws as Laws
import BoundedReduction as R
import NominalModel as Interface
import NominalOperations as N
import NominalStructure as Structure
import NominalModelCodes as Codes
import NominalTotalApplication as Application
import NominalReindexingCodes as Reindexing
import NominalContextEquality as Equality
import NormalizedSubstitution as Substitution
open Structure using (body; code)
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

expanded : T.Code n → Native.Term n
expanded t = Image.expand (Raw.erase t)

environment : {Γ : N.Con} → (Fin n → N.Tm Γ) → Fin n → Native.Term _
environment ν i = body (ν i)

Meaning : {Γ : N.Con} (ν : Fin n → N.Tm Γ) → T.Code n → N.Tm Γ → Set
Meaning ν t v = ∥ Native.Beta (R.replace (environment ν) (expanded t)) (body v) ∥₁

atom-replace : (σ : Fin m → Native.Term n) (h : A.CatalogueAtom)
  → Image.expand (Raw.atom-code h) ≡ R.replace σ (Image.expand (Raw.atom-code h))
atom-replace σ (A.base (A.K a b)) = refl
atom-replace σ (A.base (A.P a b)) = refl
atom-replace σ (A.base (A.S a b c)) = refl
atom-replace σ (A.classifier h) = Atoms.classifier-replace σ h
atom-replace σ (A.stage s) = Telescope.subject-replace σ s
atom-replace σ (A.I1 a) = refl
atom-replace σ (A.I6 a b) = refl
atom-replace σ (A.I7 a b) = refl
atom-replace σ (A.P3 a b c) = refl

variable-meaning : {Γ : N.Con} (ν : Fin n → N.Tm Γ) (i : Fin n)
  → Meaning ν (T.var i) (ν i)
variable-meaning ν i = ∣ Native.beta-refl ∣₁

module Operations (model : Interface.Model) (codes : Codes.CodeLaws model)
  (action : Reindexing.Reindexing model) (application : Application.TotalApplication model) where
  module M = Structure.Structure model
  module C = Codes.CodeLaws codes
  module Op = Application.TotalApplication application

  abstract
    universe-code : {Γ : M.Con} (i : Nat) → body (M.univ {Γ} i) ≡ R.U i
    universe-code i = sym (C.El-code zero (M.univ i) (M.univ-type i))
      ∙ cong code (M.El-univ i) ∙ C.universe-code i

    universe : {Γ : M.Con} (ν : Fin n → M.Tm Γ) (i : Nat)
      → Meaning ν (T.universe i) (M.univ i)
    universe ν i = ∣ Inversion.beta-path (sym (universe-code i)) ∣₁

    atom : {Γ : M.Con} (ν : Fin n → M.Tm Γ) (h : A.CatalogueAtom)
      (t : M.Tm M.ε) → body t ≡ Image.expand (Raw.atom-code h)
      → Meaning ν (T.atom h) (M.subTm t M.eps)
    atom {Γ = Γ} ν h t p = PT.map (λ e → Native.beta-trans
      (Inversion.beta-path (sym (atom-replace (environment ν) h)
        ∙ atom-replace (Substitution.sub-images (N.rawSub (M.eps {Γ}))) h
        ∙ cong (R.replace (Substitution.sub-images (N.rawSub (M.eps {Γ})))) (sym p))) e)
      (Reindexing.Reindexing.term-sound action t M.eps)

    application-step : {Γ : M.Con} (ν : Fin n → M.Tm Γ) (a b : Nat)
      (D E f x : T.Code n) (f′ x′ : M.Tm Γ)
      {d e : Nat} (V : M.Ty Γ d) (W : M.Ty (M.ext Γ V) e)
      (pf : M.tyOf f′ ≡ (max (suc d) e , M.Pi V W))
      (px : M.tyOf x′ ≡ (d , M.subTy V M.id))
      → Meaning ν f f′ → Meaning ν x x′
      → Meaning ν (T.application a b D E f x) (Op.apply f′ x′)
    application-step ν a b D E f x f′ x′ V W pf px rf rx = PT.rec2 squash₁
      (λ p q → PT.map (Native.beta-trans (Algebra.beta-app p q))
        (Op.apply-sound V W f′ x′ pf px)) rf rx

abstract
  literal-image : {Γ : N.Con} {a : Nat} (D : N.Ty Γ a)
    (ν : Fin n → N.Tm Γ) (ν′ : Fin (suc n) → N.Tm (N.ext Γ D))
    (A F : T.Code n) (B : T.Code (suc n)) (f : N.Tm Γ) (b : N.Tm (N.ext Γ D))
    → Pattern.Image (Pattern.erase A) (Pattern.erase F) (Pattern.erase B)
    → ∥ Native.Beta (R.replace (environment ν) (expanded A)) (code D) ∥₁
    → environment ν′ ≡ R.liftSubstitution (environment ν)
    → Meaning ν F f → Meaning ν′ B b
    → ∥ Native.Beta (body f) (R.lam (code D) (body b)) ∥₁
  literal-image D ν ν′ A F B f b im pD env pF pB = PT.rec2 squash₁
    (λ d f′ → PT.map (λ b′ → Laws.literal-image (environment ν) (code D) (body b) (body f)
      (Embed.annotated-image im) d
      (subst (λ σ → Native.Beta (R.replace σ (expanded B)) (body b)) env b′) f′) pB) pD pF

  image-path : {Γ : N.Con} {a : Nat} (D : N.Ty Γ a)
    (f g : N.Tm Γ) (b c : N.Tm (N.ext Γ D))
    → ∥ Native.Beta (body f) (R.lam (code D) (body b)) ∥₁
    → ∥ Native.Beta (body g) (R.lam (code D) (body c)) ∥₁
    → b ≡ c → f ≡ g
  image-path D f g b c pf pg e = Equality.term-beta f g (PT.rec2 squash₁
    (λ p q → ∣ Native.beta-trans p (Native.beta-trans
      (Algebra.beta-lam Native.beta-refl (Inversion.beta-path (cong body e))) (Native.beta-sym q)) ∣₁) pf pg)

  reconstruction : {Γ : N.Con} (h : A.CatalogueAtom) (f v : N.Tm Γ)
    → body f ≡ Image.expand (Raw.atom-code h)
    → Meaning (λ ()) (Catalogue.canonical h) v → f ≡ v
  reconstruction h f v pf pv = Equality.term-beta f v (PT.map (λ e → Native.beta-trans
    (Inversion.beta-path (pf ∙ atom-replace (λ ()) h)) (Native.beta-trans
      (Algebra.beta-replace (λ ()) (Native.beta-sym (Confluence.steps-beta (CatalogueProofs.forward h)))) e)) pv)
