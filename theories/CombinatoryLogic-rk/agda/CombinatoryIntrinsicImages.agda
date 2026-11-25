{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicImages where

-- An abstraction image is witnessed by literal I/K/S program syntax together
-- with actual source realizations and source typing. A function beta law alone
-- does not qualify a program, so this interface adds no unrestricted eta rule.
open import PTSPrelude
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryBracketCorrectness as Typed
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryAnnotatedBracketProofs as CompilerProofs
import CombinatoryRawBracket as Raw
import CombinatoryAbstraction as Abstraction
import CombinatoryRealizationUnique as Unique
import DependentBracketImages as Runtime
import BoundedReduction as R
private module S = A.CatalogueSource

module InContext {n : Nat} (Ω : S.Context n) (a : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  private module Bracket = Typed.InContext Ω a D D′ rd pd
  open Bracket public using (domain; extended; program)

  record Image (t : S.Code (suc n)) (body : C.Tm (S.world extended))
    (f : S.Code n) (value : C.Tm (S.world Ω)) : Set where
    field
      body-realizes : S.Realizes extended t body
      value-realizes : S.Realizes Ω f value
      sorted : C.tyOf value ≡ Typed.abstract-type domain (C.tyOf body)
      literal : Runtime.Image (Raw.erase D) (Raw.erase f) (Raw.erase t)
      law : Abstraction.Law domain body value

  -- Exact forward annotated native beta expansion is a theorem of the fixed
  -- image grammar; neither native equality nor native typing is an input.
  forward : ∀ {t body f value} → Image t body f value
    → R.Steps (Runtime.expand (Raw.erase f))
      (R.lam (Runtime.expand (Raw.erase D)) (Runtime.expand (Raw.erase t)))
  forward image = Runtime.image-sound (Image.literal image)

  value : ∀ {t body} → S.Realizes extended t body → C.Tm (S.world Ω)
  value p = Bracket.Result.value (Bracket.compile p)

  compiled : ∀ {t body} (p : S.Realizes extended t body)
    → Image t body (program t) (value p)
  compiled {t} p = record
    { body-realizes = p
    ; value-realizes = Bracket.Result.realizes (Bracket.compile p)
    ; sorted = Bracket.Result.sorted (Bracket.compile p)
    ; literal = CompilerProofs.compiles-to-image A.classifier-program
        (S.declaration Ω) a D t
    ; law = Bracket.Result.law (Bracket.compile p)
    }

  -- Source results, as well as runtime code, do not depend on the supplied
  -- realization witness. This follows inside the source quotient itself.
  value-independent : ∀ {t u v} (p : S.Realizes extended t u) (q : S.Realizes extended t v)
    → value p ≡ value q
  value-independent p q = Unique.Catalogue.unique
    (Image.value-realizes (compiled p)) (Image.value-realizes (compiled q))

  value-congruent : ∀ {t u body body′}
    (p : S.Realizes extended t body) (q : S.Realizes extended u body′)
    → t ≡ u → value p ≡ value q
  value-congruent p q e = Unique.Catalogue.along
    (Image.value-realizes (compiled p)) (Image.value-realizes (compiled q)) (cong program e)
