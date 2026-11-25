{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryEqualityRuleProofs where

-- Structural compilation of equality proofs into the fixed finite table.
-- The only remaining table input is its fixed-catalogue head expansion data.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import ChurchRuleSyntax as R
import ChurchRuleExtension as E
import CombinatoryDataTree as D
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as Eq
import CombinatoryLiteralReadback as L
import CombinatoryImageRules as Image
import CombinatoryReadbackRules as Readback
import CombinatorySubstitutionRules as Substitution
import CombinatoryEqualityRules as Rules
open Image using (Tuple; []; _∷_; lookup; one; two)
open Readback using (three)
private variable k m n : Nat

four : {P : Fin 4 → Set} → P fzero → P (fsuc fzero) → P (fsuc (fsuc fzero)) → P (fsuc (fsuc (fsuc fzero)))
  → (i : Fin 4) → P i
four {P} p q r s i = St.fin-cases P i p (three q r s)

literal-closed : (ρ : Fin zero → Fin n) (t : P.Code zero) → D.literal (P.rename ρ t) ≡ D.literal t
literal-closed ρ (P.universe r) = refl
literal-closed ρ (P.atom h) = refl
literal-closed ρ (P.var ())
literal-closed ρ (f P.· x) = cong₂ (λ f x → D.tag 3 (D.field2 f x)) (literal-closed ρ f) (literal-closed ρ x)

module Into (target : Fin k → R.Rule) (indices : Fin 38 → Fin k)
  (agrees : ∀ i → target (indices i) ≡ Rules.rules i) where
  action : (i : Fin 38) → E.Action target (Rules.rules i)
  action i = E.invoke target (indices i) (Rules.rules i) (agrees i)
  embed : {J : D.Tree} → R.Derivation Rules.rules J → R.Derivation target J
  embed = E.map Rules.rules target indices agrees
  substitution : (σ : Fin m → P.Code n) (t : P.Code m)
    → R.Derivation target (Substitution.substituted (Substitution.environment σ) (D.literal t) (D.literal (Eq.replace σ t)))
  substitution σ t = embed (E.extend Substitution.schemas Rules.new-schemas (Substitution.represented σ t))
  single : (x : P.Code n) (t : P.Code (suc n))
    → R.Derivation target (Substitution.single-judgment (D.literal x) (D.literal t) (D.literal (Eq.replace (Eq.single x) t)))
  single x t = embed (E.extend Substitution.schemas Rules.new-schemas (Substitution.single-proof x t))
  readback : {t : P.Code n} {F : L.Shape n} → L.Reads t F
    → R.Derivation target (Readback.judgment (D.literal t) (L.shape F))
  readback p = embed (E.extend Substitution.schemas Rules.new-schemas
    (E.extend Readback.schemas Substitution.new-schemas (Readback.represented p)))
  image : {A f : P.Code n} {b : P.Code (suc n)} → P.Image A f b
    → R.Derivation target (Image.image-judgment (D.literal A) (D.literal f) (D.literal b))
  image p = embed (E.extend Substitution.schemas Rules.new-schemas
    (E.extend Readback.schemas Substitution.new-schemas (Readback.image-proof p)))

  environments : (σ τ : Fin m → P.Code n)
    → (∀ i → R.Derivation target (Rules.equation (D.literal (σ i)) (D.literal (τ i))))
    → R.Derivation target (Rules.environment-equation (Substitution.environment σ) (Substitution.environment τ))
  environments {m = zero} σ τ ds = action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (λ ()) (λ ())
  environments {m = suc m} σ τ ds = action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
    (lookup (D.literal (σ fzero) ∷ D.literal (τ fzero) ∷ Substitution.environment (λ i → σ (fsuc i)) ∷ Substitution.environment (λ i → τ (fsuc i)) ∷ []))
    (two (ds fzero) (environments (λ i → σ (fsuc i)) (λ i → τ (fsuc i)) (λ i → ds (fsuc i))))

  module FixedHeads
    (head-shape : A.CatalogueAtom → L.Shape zero)
    (head-readback : (h : A.CatalogueAtom) → L.Reads (P.erase (Catalogue.canonical h)) (head-shape h))
    (head-proof : (h : A.CatalogueAtom) → R.Derivation target (Rules.head-judgment (D.atom h) (L.shape (head-shape h)))) where
    represented : {t u : P.Code n} → Eq._≈_ t u → R.Derivation target (Rules.equation (D.literal t) (D.literal u))
    represented (Eq.refl≈ {t = t}) = action (E.right 23 fzero) (lookup (D.literal t ∷ [])) (λ ())
    represented (Eq.sym≈ {t = t} {u = u} p) = action (E.right 23 (fsuc fzero)) (lookup (D.literal t ∷ D.literal u ∷ [])) (one (represented p))
    represented (Eq.trans≈ {t = t} {u = u} {v = v} p q) = action (E.right 23 (fsuc (fsuc fzero))) (lookup (D.literal t ∷ D.literal u ∷ D.literal v ∷ [])) (two (represented p) (represented q))
    represented (Eq.application {f = f} {g = g} {x = x} {y = y} p q) = action (E.right 23 (fsuc (fsuc (fsuc fzero))))
      (lookup (D.literal f ∷ D.literal g ∷ D.literal x ∷ D.literal y ∷ [])) (two (represented p) (represented q))
    represented (Eq.beta-I a A x) = action (E.right 23 (fsuc (fsuc (fsuc (fsuc fzero)))))
      (lookup (D.number a ∷ D.literal A ∷ D.literal x ∷ [])) (λ ())
    represented (Eq.beta-K a b A B x y) = action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
      (lookup (D.number a ∷ D.number b ∷ D.literal A ∷ D.literal B ∷ D.literal x ∷ D.literal y ∷ [])) (λ ())
    represented (Eq.beta-S a b c A B C f g x) = action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
      (lookup (D.number a ∷ D.number b ∷ D.number c ∷ D.literal A ∷ D.literal B ∷ D.literal C ∷ D.literal f ∷ D.literal g ∷ D.literal x ∷ [])) (λ ())
    represented (Eq.beta-I7 a b A x) = action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
      (lookup (D.number a ∷ D.number b ∷ D.literal A ∷ D.literal x ∷ [])) (λ ())
    represented (Eq.image {D = D₀} {E = E₀} {f = f} {g = g} {b = b} {c = c} im im′ p q) = action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
      (lookup (D.literal D₀ ∷ D.literal E₀ ∷ D.literal f ∷ D.literal g ∷ D.literal b ∷ D.literal c ∷ []))
      (four (image im) (image im′) (represented p) (represented q))
    represented (Eq.product {D = D₀} {E = E₀} {f = f} {g = g} {b = b} {c = c} a r a′ r′ im im′ p q) = action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
      (lookup (D.number a ∷ D.number r ∷ D.number a′ ∷ D.number r′ ∷ D.literal D₀ ∷ D.literal E₀ ∷ D.literal f ∷ D.literal g ∷ D.literal b ∷ D.literal c ∷ []))
      (four (image im) (image im′) (represented p) (represented q))
    represented (Eq.beta-image {D = D₀} {f = f} {b = b} im x) = action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
      (lookup (D.literal D₀ ∷ D.literal f ∷ D.literal b ∷ D.literal x ∷ D.literal (Eq.replace (Eq.single x) b) ∷ []))
      (two (image im) (single x b))
    represented (Eq.reconstruction h) = subst
      (λ t → R.Derivation target (Rules.equation (D.tag 1 (D.field1 (D.atom h))) t))
      (sym (literal-closed (λ ()) (P.erase (Catalogue.canonical h))))
      (action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
        (lookup (D.atom h ∷ L.shape (head-shape h) ∷ D.literal (P.erase (Catalogue.canonical h)) ∷ []))
        (two (head-proof h) (readback (head-readback h))))
    represented (Eq.substitution {t = t} {u = u} σ τ p ds) = action (E.right 23 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
      (lookup (Substitution.environment σ ∷ Substitution.environment τ ∷ D.literal t ∷ D.literal u ∷ D.literal (Eq.replace σ t) ∷ D.literal (Eq.replace τ u) ∷ []))
      (four (represented p) (environments σ τ (λ i → represented (ds i))) (substitution σ t) (substitution τ u))
