{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPackageStructure where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import StrongCombinatory as C
import CatalogueStages as St
import CombinatoryTypedPackages as Q
open C.Catalogue using (Telescope; end; done; step; fold; prefix; remaining)

prepend : ∀ {Γ a} (A : C.Ty Γ a) → Q.Package (C.ext Γ A) → Q.Package Γ
prepend A (Q.pack n rs T r D) = Q.pack (suc n) (_ St.∷ rs) (step A T) r D

partial : ∀ {Γ n r} {rs : St.Ranks n} (T : Telescope Γ rs)
  → C.Ty (end T) r → Fin (suc n) → Q.Package Γ
partial T D e = Q.from (prefix T e) (remaining T D e)

zero-path : ∀ {Γ n r} {rs : St.Ranks n} (T : Telescope Γ rs) (D : C.Ty (end T) r)
  → partial T D fzero ≡ Q.from done (fold T D)
zero-path done D = refl
zero-path (step A T) D = refl

step-path : ∀ {Γ n a r} {rs : St.Ranks n} (A : C.Ty Γ a)
  (T : Telescope (C.ext Γ A) rs) (D : C.Ty (end T) r) (e : Fin (suc n))
  → partial (step A T) D (fsuc e) ≡ prepend A (partial T D e)
step-path A T D e = refl

module Five {Γ : C.Con} {a b c d e n r : Nat} {rs : St.Ranks n}
  (A : C.Ty Γ a) (B : C.Ty (C.ext Γ A) b)
  (C₀ : C.Ty (C.ext (C.ext Γ A) B) c)
  (D : C.Ty (C.ext (C.ext (C.ext Γ A) B) C₀) d)
  (E : C.Ty (C.ext (C.ext (C.ext (C.ext Γ A) B) C₀) D) e)
  (T : Telescope (C.ext (C.ext (C.ext (C.ext (C.ext Γ A) B) C₀) D) E) rs)
  (F : C.Ty (end T) r) where
  private
    T₄ = step E T
    T₃ = step D T₄
    T₂ = step C₀ T₃
    T₁ = step B T₂
    T₀ = step A T₁
  literal : Q.Package Γ
  literal = prepend A (prepend B (prepend C₀ (prepend D (prepend E (Q.from done (fold T F))))))
  path : partial T₀ F (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) ≡ literal
  path = step-path A T₁ F (fsuc (fsuc (fsuc (fsuc fzero))))
    ∙ cong (prepend A) (step-path B T₂ F (fsuc (fsuc (fsuc fzero)))
    ∙ cong (prepend B) (step-path C₀ T₃ F (fsuc (fsuc fzero))
    ∙ cong (prepend C₀) (step-path D T₄ F (fsuc fzero)
    ∙ cong (prepend D) (step-path E T F fzero
    ∙ cong (prepend E) (zero-path T F)))))
