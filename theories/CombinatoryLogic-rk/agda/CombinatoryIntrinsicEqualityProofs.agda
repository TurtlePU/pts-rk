{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicEqualityProofs where

-- Compile actual finite all-sort equality certificates. Original expansion
-- equality and every metadata endpoint are explicit schema premises.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Foundations.Prelude using (~_)
open import Cubical.Data.Unit using (Unit; tt)
import CombinatoryAnnotatedCode as A
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicEquality as E
import CombinatoryIntrinsicRules as Old
import CombinatoryIntrinsicRuleProofs as P
import CombinatoryExpansionRules as Expansion
import CombinatoryExpansionRuleProofs as EP
import CombinatoryExpansionTyping as ET
import CombinatoryIntrinsicEqualityRules as S
import CombinatoryDataTree as D
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; one; two)
private module Code = A.Syntax A.CatalogueAtom
private variable n m : Nat

images context : D.Tree → D.Tree → D.Tree
images s t = D.tag 35 (D.field2 s t)
context g d = D.tag 36 (D.field2 g d)
type : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
type g a d b e = D.tag 37 (D.field3 g (D.field2 a d) (D.field2 b e))
term : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
term g t a d u b e = D.tag 38 (D.field3 g (D.field3 t a d) (D.field3 u b e))
substitution : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
substitution g d s t = D.tag 39 (D.field4 g d s t)

lift-proof : {J : D.Tree} → R.Derivation Old.rules J → R.Derivation S.rules J
lift-proof = Extension.extend Old.schemas S.new-schemas
expand : (t : Code.Code n) → R.Derivation S.rules (P.expanded (D.annotated t) (EP.term (C.expand t)))
expand t = lift-proof (P.expand-proof t)
equal : {t u : ET.Shape n} → ET.Equal t u
  → R.Derivation S.rules (EP.equal (EP.term t) (EP.term u))
equal p = lift-proof (P.lift-proof (EP.equal-proof p))

private
  ImageData : Nat → Nat → Set
  ImageData n zero = Unit
  ImageData n (suc m) = Σ (Code.Code n) (λ _ → C.Images n m)
  image-data : (σ : C.Images n m) → ImageData n m
  image-data C.nil = tt
  image-data (C.cons t σ) = t , σ
  from-data : {n m : Nat} → ImageData n m → C.Images n m
  from-data {m = zero} d = C.nil
  from-data {m = suc m} d = C.cons (fst d) (snd d)
  image-exact : (σ : C.Images n m) → from-data (image-data σ) ≡ σ
  image-exact C.nil = refl
  image-exact (C.cons t σ) = refl

images-proof : (σ τ : C.Images n m) → E.Images σ τ
  → R.Derivation S.rules (images (P.images σ) (P.images τ))
images-proof C.nil τ eq = subst (λ τ → R.Derivation S.rules (images D.leaf (P.images τ)))
  (image-exact τ) (S.run-images-empty (λ ()) (λ ()))
images-proof (C.cons t σ) τ eq =
  let tuple = image-data τ
      u = fst tuple
      tail = snd tuple
      exact = image-exact τ
      equalities = transport (λ i → E.Images (C.cons t σ) (exact (~ i))) eq
      result = S.run-images-cons
        (lookup (D.annotated t ∷ D.annotated u ∷ P.images σ ∷ P.images tail
          ∷ EP.term (C.expand t) ∷ EP.term (C.expand u) ∷ []))
        (P.cons-proof (expand t) (P.cons-proof (expand u)
          (P.cons-proof (equal (equalities fzero))
            (one (images-proof σ tail (λ i → equalities (fsuc i)))))))
  in subst (λ τ → R.Derivation S.rules (images (P.images (C.cons t σ)) (P.images τ))) exact result

context-proof : {Γ Δ : C.Context n} → E.Context Γ Δ
  → R.Derivation S.rules (context (P.context Γ) (P.context Δ))
context-proof E.empty = S.run-context-empty (λ ()) (λ ())
context-proof (E.extend {Γ = Γ} {Δ} {r} {D = D₀} {F} p d e eq) = S.run-context-extend
  (lookup (P.context Γ ∷ P.context Δ ∷ D.number r ∷ D.annotated D₀ ∷ D.annotated F
    ∷ EP.term (C.expand D₀) ∷ EP.term (C.expand F) ∷ []))
  (P.cons-proof (context-proof p) (P.cons-proof (lift-proof (P.form-proof d))
    (P.cons-proof (lift-proof (P.form-proof e)) (P.cons-proof (expand D₀)
      (P.cons-proof (expand F) (one (equal eq)))))))

type-proof : {Γ : C.Context n} {a b : Nat} {D₀ F : Code.Code n} → E.Type Γ a D₀ b F
  → R.Derivation S.rules (type (P.context Γ) (D.number a) (D.annotated D₀) (D.number b) (D.annotated F))
type-proof {Γ = Γ} {a} {b} {D₀} {F} (E.type d e eq) = S.run-type
  (lookup (P.context Γ ∷ D.number a ∷ D.annotated D₀ ∷ D.number b ∷ D.annotated F
    ∷ EP.term (C.expand D₀) ∷ EP.term (C.expand F) ∷ []))
  (P.cons-proof (lift-proof (P.form-proof d)) (P.cons-proof (lift-proof (P.form-proof e))
    (P.cons-proof (expand D₀) (P.cons-proof (expand F) (one (equal eq))))))

term-proof : {Γ : C.Context n} {a b : Nat} {t D₀ u F : Code.Code n} → E.Term Γ t a D₀ u b F
  → R.Derivation S.rules (term (P.context Γ) (D.annotated t) (D.number a) (D.annotated D₀)
      (D.annotated u) (D.number b) (D.annotated F))
term-proof {Γ = Γ} {a} {b} {t} {D₀} {u} {F} (E.term p q eq) = S.run-term
  (lookup (P.context Γ ∷ D.annotated t ∷ D.number a ∷ D.annotated D₀ ∷ D.annotated u
    ∷ D.number b ∷ D.annotated F ∷ EP.term (C.expand t) ∷ EP.term (C.expand u) ∷ []))
  (P.cons-proof (lift-proof (P.has-proof p)) (P.cons-proof (lift-proof (P.has-proof q))
    (P.cons-proof (expand t) (P.cons-proof (expand u) (one (equal eq))))))

substitution-proof : {Γ : C.Context n} {Δ : C.Context m} {σ τ : C.Images n m}
  → E.Substitution Γ Δ σ τ
  → R.Derivation S.rules (substitution (P.context Γ) (P.context Δ) (P.images σ) (P.images τ))
substitution-proof {Γ = Γ} {Δ} {σ} {τ} (E.substitution p q eq) = S.run-substitution
  (lookup (P.context Γ ∷ P.context Δ ∷ P.images σ ∷ P.images τ ∷ []))
  (P.cons-proof (lift-proof (P.sub-proof p)) (two (lift-proof (P.sub-proof q)) (images-proof σ τ eq)))

data Judgment : Set where
  images-at : (σ τ : C.Images n m) → Judgment
  context-at : (Γ Δ : C.Context n) → Judgment
  type-at : (Γ : C.Context n) (a : Nat) (D : Code.Code n) (b : Nat) (F : Code.Code n) → Judgment
  term-at : (Γ : C.Context n) (t : Code.Code n) (a : Nat) (D : Code.Code n)
    (u : Code.Code n) (b : Nat) (F : Code.Code n) → Judgment
  sub-at : (Γ : C.Context n) (Δ : C.Context m) (σ τ : C.Images n m) → Judgment

index : Judgment → D.Tree
index (images-at σ τ) = images (P.images σ) (P.images τ)
index (context-at Γ Δ) = context (P.context Γ) (P.context Δ)
index (type-at Γ a D₀ b F) = type (P.context Γ) (D.number a) (D.annotated D₀) (D.number b) (D.annotated F)
index (term-at Γ t a D₀ u b F) = term (P.context Γ) (D.annotated t) (D.number a) (D.annotated D₀)
  (D.annotated u) (D.number b) (D.annotated F)
index (sub-at Γ Δ σ τ) = substitution (P.context Γ) (P.context Δ) (P.images σ) (P.images τ)

Certificate : Judgment → Set
Certificate (images-at σ τ) = E.Images σ τ
Certificate (context-at Γ Δ) = E.Context Γ Δ
Certificate (type-at Γ a D₀ b F) = E.Type Γ a D₀ b F
Certificate (term-at Γ t a D₀ u b F) = E.Term Γ t a D₀ u b F
Certificate (sub-at Γ Δ σ τ) = E.Substitution Γ Δ σ τ

represented : (J : Judgment) → Certificate J → R.Derivation S.rules (index J)
represented (images-at σ τ) = images-proof σ τ
represented (context-at Γ Δ) = context-proof
represented (type-at Γ a D₀ b F) = type-proof
represented (term-at Γ t a D₀ u b F) = term-proof
represented (sub-at Γ Δ σ τ) = substitution-proof
