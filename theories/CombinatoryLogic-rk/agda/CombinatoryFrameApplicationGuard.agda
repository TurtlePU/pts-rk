{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFrameApplicationGuard where

-- The context-relative application case also accepts the primitive guard;
-- its extra identity-substitution path is derived, not an input restriction.
open import PTSPrelude
import StrongCombinatory as C
import CombinatoryRepresentationFrames as Frames
import CombinatoryFrameApplication as Application
import CombinatoryTransport as Transport

abstract
  application : ∀ {Γ a b} (A : C.Ty Γ a) (B : C.Ty (C.ext Γ A) b)
    (f x : C.Tm Γ) (pf : C.tyOf f ≡ (max (suc a) b , C.Pi A B))
    (px : C.tyOf x ≡ (a , C.subTy A C.id)) (F : Frames.Frame Γ)
    → Frames.TyGraph A F → ((G : Frames.Frame (C.ext Γ A)) → Frames.TyGraph B G)
    → Frames.TmGraph f F → Frames.TmGraph x F
    → Frames.TmGraph (C.app-guarded A B f x pf px) F
  application {a = a} {b} A B f x pf px F da db df dx =
    subst (λ t → Frames.TmGraph t F) result-path
      (Application.at-frame A B f x pf ordinary F da db df dx)
    where
    ordinary : C.tyOf x ≡ (a , A)
    ordinary = px ∙ λ i → a , C.ty-id A i
    result-path : C.app A B f x pf ordinary ≡ C.app-guarded A B f x pf px
    result-path = Transport.runAp-cong (C.makeAp {f = f} {x = x} A B pf ordinary)
      (C.ap a b A B pf px) refl refl refl
