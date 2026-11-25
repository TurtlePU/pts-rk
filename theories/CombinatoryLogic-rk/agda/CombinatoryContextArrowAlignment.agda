{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryContextArrowAlignment where

-- Transport a genuine source substitution between aligned environments.
-- The computed image values remain the same transported source values.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (fromPathP; transport-filler)
open import FiniteSyntax using (Fin)
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryContextAlignment as Alignment
private module S = A.CatalogueSource

module Move {n m : Nat} {Ω Ω′ : S.Context n} {Ψ Ψ′ : S.Context m}
  (domain : Alignment.Related Ω Ω′) (codomain : Alignment.Related Ψ Ψ′)
  (σ : Q.Sub (S.world Ω) (S.world Ψ)) where
  private
    p = Alignment.Related.world domain
    q = Alignment.Related.world codomain
  arrow : Q.Sub (S.world Ω′) (S.world Ψ′)
  arrow = transport (λ i → Q.Sub (p i) (q i)) σ
  arrows : PathP (λ i → Q.Sub (p i) (q i)) σ arrow
  arrows = transport-filler (λ i → Q.Sub (p i) (q i)) σ
  image : (k : Fin m)
    → subst Q.Tm p (Q.subTm (S.environment Ψ k) σ)
      ≡ Q.subTm (S.environment Ψ′ k) arrow
  image k = fromPathP (λ i → Q.subTm (Alignment.Related.variables codomain i k) (arrows i))
  realizes : {t : S.Code n} (k : Fin m)
    → S.Realizes Ω t (Q.subTm (S.environment Ψ k) σ)
    → S.Realizes Ω′ t (Q.subTm (S.environment Ψ′ k) arrow)
  realizes {t} k rt = subst (S.Realizes Ω′ t) (image k) (Alignment.realizes domain rt)
