{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizationTransport where

-- Different ordinary application certificates compute the same source
-- term whenever their endpoints and result type agree. Pi injectivity is
-- neither assumed nor required.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
open import CombinatoryTransport using (app-natural-result)

private variable Γ : C.Con

application-unique-at-result : {f x : C.Tm Γ} (d e : C.Ap f x)
  → C.apTy d ≡ C.apTy e → C.runAp d ≡ C.runAp e
application-unique-at-result {f = f} {x = x} d e p = sym (C.tm-id (C.runAp d))
  ∙ app-natural-result d C.id (C.tm-id f) (C.tm-id x) e
      ((λ i → fst (C.apTy d) , C.ty-id (snd (C.apTy d)) i) ∙ p)

application-unique-at-universe : {f x : C.Tm Γ} (d e : C.Ap f x) (r : Nat)
  → C.apTy d ≡ (zero , C.U r) → C.apTy e ≡ (zero , C.U r)
  → C.runAp d ≡ C.runAp e
application-unique-at-universe d e r p q = application-unique-at-result d e (p ∙ sym q)

retarget-realized-application : ∀ {n} (Ω : A.CatalogueSource.Context n)
  (t : A.CatalogueSource.Code n) {f x : C.Tm (A.CatalogueSource.world Ω)}
  (d e : C.Ap f x) → A.CatalogueSource.Realizes Ω t (C.runAp d)
  → C.apTy d ≡ C.apTy e → A.CatalogueSource.Realizes Ω t (C.runAp e)
retarget-realized-application Ω t d e q p =
  subst (A.CatalogueSource.Realizes Ω t) (application-unique-at-result d e p) q
