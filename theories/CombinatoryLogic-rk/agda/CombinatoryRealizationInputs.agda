{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizationInputs where

-- Invert the four literal children of a realized annotated application.
-- The eliminator follows the derivation at its own code index; it does not
-- assume injectivity of quotient terms or of their computed classifiers.
open import PTSPrelude
open import Cubical.Data.Unit.Base using (Unit; tt)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryLogical as L
private module S = A.CatalogueSource

module _ {n : Nat} (Ω : S.Context n) where
  record Application (a b : Nat) (D E f x : S.Code n)
    (v : C.Tm (S.world Ω)) : Set where
    field
      domain family function argument : C.Tm (S.world Ω)
      domain-realized : S.Realizes Ω D domain
      family-realized : S.Realizes Ω E family
      function-realized : S.Realizes Ω f function
      argument-realized : S.Realizes Ω x argument
      domain-typed : C.tyOf domain ≡ (zero , C.U a)
      family-typed : C.tyOf family ≡ (suc a , C.Pi (C.El a domain domain-typed) (C.U b))
      function-typed : C.tyOf function ≡ (max (suc a) b ,
        C.Pi (C.El a domain domain-typed)
          (L.productFamily a b (domain , domain-typed) (family , family-typed)))
      argument-typed : C.tyOf argument ≡ (a , C.El a domain domain-typed)
      value-path : v ≡ C.runAp (C.makeAp {f = function} {x = argument}
        (C.El a domain domain-typed)
        (L.productFamily a b (domain , domain-typed) (family , family-typed))
        function-typed argument-typed)
  open Application public

  Inputs : S.Code n → C.Tm (S.world Ω) → Set
  Inputs (S.application a b D E f x) v = Application a b D E f x v
  Inputs _ v = Unit

  inputs : ∀ {code v} → S.Realizes Ω code v → Inputs code v
  inputs (S.universe-code i) = tt
  inputs (S.atom-code h) = tt
  inputs (S.variable-code i) = tt
  inputs (S.application-code a b {A′ = D} {B′ = E} {f′ = f} {x′ = x} rd re rf rx pD pE pf px) = record
    { domain = D ; family = E ; function = f ; argument = x
    ; domain-realized = rd ; family-realized = re
    ; function-realized = rf ; argument-realized = rx
    ; domain-typed = pD ; family-typed = pE
    ; function-typed = pf ; argument-typed = px ; value-path = refl }
