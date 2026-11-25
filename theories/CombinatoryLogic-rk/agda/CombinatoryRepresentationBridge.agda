{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRepresentationBridge where

-- Intrinsic representations and the typed compiler's realization relation
-- describe the same actual source values in a represented context.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryStrongRepresentation as Representation
import CombinatoryRepNaturality as Normalize
import CombinatoryFrameAtoms as Atoms
import CombinatoryRealizationUnique as Unique
private module S = A.CatalogueSource

realizes : ∀ {n} {Ω : S.Context n} {code : S.Code n} {t : C.Tm (S.world Ω)}
  → C.Rep (S.environment Ω) code t → S.Realizes Ω code t
realizes (C.rep-universe i) = S.universe-code i
realizes {Ω = Ω} (C.rep-atom h g) = subst (S.Realizes Ω (S.atom h))
  (cong (λ t → C.subTm t (C.eps {Γ = S.world Ω}))
    (sym (Representation.head h) ∙ cong (C.atomTerm h)
      (Atoms.atom-guards h (Representation.guard h) g))) (S.atom-code h)
realizes (C.rep-variable i) = S.variable-code i
realizes {Ω = Ω} (C.rep-application a b {D} {E} {f} {x} {D′} {E′} {f′} {x′}
  rD rE rf rx pD pE dEx pEx pf px) =
  subst (S.Realizes Ω (S.application a b D E f x)) (sym App.equal)
    (S.application-code a b (realizes rD) (realizes rE) (realizes rf) (realizes rx)
      pD pE App.function App.argument)
  where module App = Normalize.Application a b D′ E′ f′ x′ pD pE dEx pEx pf px

represents : ∀ {n} {Ω : S.Context n} {code : S.Code n} {t : C.Tm (S.world Ω)}
  → S.Realizes Ω code t → C.Rep (S.environment Ω) code t
represents = Representation.represent

unique : ∀ {n} {Ω : S.Context n} {code : S.Code n} {t u : C.Tm (S.world Ω)}
  → C.Rep (S.environment Ω) code t → C.Rep (S.environment Ω) code u → t ≡ u
unique p q = Unique.Catalogue.unique (realizes p) (realizes q)
