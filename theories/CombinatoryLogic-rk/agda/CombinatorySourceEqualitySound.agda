{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySourceEqualitySound where

-- Every new source equation is justified by ORIGINAL annotated beta.
open import PTSPrelude
open import CombinatorySourceEquality
open import DependentBracketImages
import DependentStrongEquality as Base
import CombinatoryAnnotatedCode as Code
import CombinatoryAnnotatedBracketProofs as Annotated
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryCanonicalCatalogueProofs as CatalogueProofs
import CombinatoryRawBracket as Raw
import NativeTyping as N
import BoundedReduction as R
import NativeAlgebra as A
import NativeInversion as Inversion
import NativeConfluence as Confluence
private variable n : Nat

private
  closed-atom : (h : Code.CatalogueAtom)
    → expand (Raw.atom-code {n} h) ≡ R.rename (λ ()) (expand (Raw.atom-code {zero} h))
  closed-atom h = sym (cong expand (Annotated.atom-rename (λ ()) h))
    ∙ expand-rename (λ ()) (Raw.atom-code h)

sound : {t u : Code n} → t ≈ u → N.Beta (expand t) (expand u)
sound (basic p) = Base.sound p
sound refl≈ = N.beta-refl
sound (sym≈ p) = N.beta-sym (sound p)
sound (trans≈ p q) = N.beta-trans (sound p) (sound q)
sound (application p q) = A.beta-app (sound p) (sound q)
sound (image p q eD eb) = N.beta-trans (Confluence.steps-beta (image-sound p))
  (N.beta-trans (A.beta-lam (sound eD) (sound eb))
    (N.beta-sym (Confluence.steps-beta (image-sound q))))
sound (product a r a′ r′ p q eD eb) =
  N.beta-trans (Confluence.steps-beta (Base.product-image-sound a r p))
    (N.beta-trans (A.beta-pi (sound eD) (sound eb))
      (N.beta-sym (Confluence.steps-beta (Base.product-image-sound a′ r′ q))))
sound (reconstruction h) = N.beta-trans (Inversion.beta-path (closed-atom h))
  (N.beta-trans (A.beta-rename (λ ()) (N.beta-sym (Confluence.steps-beta (CatalogueProofs.forward h))))
    (Inversion.beta-path (sym (expand-rename (λ ()) (Raw.erase (Catalogue.canonical h))))))
sound (substitution {t = t} {u} σ τ p q) =
  N.beta-trans (Inversion.beta-path (expand-replace σ t))
    (N.beta-trans (A.beta-replace (λ i → expand (σ i)) (sound p))
      (N.beta-trans (A.beta-replace-images (λ i → expand (σ i)) (λ i → expand (τ i))
        (λ i → sound (q i)) (expand u))
        (Inversion.beta-path (sym (expand-replace τ u)))))
