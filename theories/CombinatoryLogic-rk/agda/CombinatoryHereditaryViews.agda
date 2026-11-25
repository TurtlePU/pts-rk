{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHereditaryViews where

-- Exact contracts for the executable one-layer source views.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj; ¬nothing≡just)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Nat.Order using (_<_)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedBracketProofs as CP
import CombinatoryAnnotatedOpening as O
import CombinatoryAnnotatedOpeningProofs as OP
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryHereditary as H
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

function-compile : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (body : T.Code (suc n))
  → H.function-view (C.compile cls Γ a D body) ≡ just (H.function a D body)
function-compile cls Γ a D (T.universe i) = refl
function-compile cls Γ a D (T.atom h) = refl
function-compile cls Γ a D (T.var i) = St.fin-cases
  (λ i → H.function-view (C.compile cls Γ a D (T.var i)) ≡ just (H.function a D (T.var i))) i refl (λ _ → refl)
function-compile cls Γ a D body@(T.application b c E F f x)
  with O.unbracket (C.compile cls Γ a D body) | OP.compile-opens cls Γ a D body
... | nothing | p = rec (¬nothing≡just p)
... | just v | p = cong (λ b → just (H.function a D b)) (just-inj v body p)

product-compile : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (body : T.Code (suc n))
  → H.product-view (C.compile cls Γ a D body) ≡ nothing
product-compile cls Γ a D (T.universe i) = refl
product-compile cls Γ a D (T.atom h) = refl
product-compile cls Γ a D (T.var i) = St.fin-cases
  (λ i → H.product-view (C.compile cls Γ a D (T.var i)) ≡ nothing) i refl (λ _ → refl)
product-compile cls Γ a D (T.application b c E F f x) = refl

function-product : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (E : T.Code (suc n))
  → H.function-view (Atoms.product Γ a b D E) ≡ nothing
function-product Γ a b D E = refl

product-product : (Γ : C.Context n) (a b : Nat) (D : T.Code n) (E : T.Code (suc n))
  → H.product-view (Atoms.product Γ a b D E) ≡ just (H.product a b D E)
product-product Γ a b D E with O.unbracket (C.compile-fixed Γ a D E) | OP.compile-opens A.classifier-program Γ a D E
... | nothing | p = rec (¬nothing≡just p)
... | just v | p = cong (λ E → just (H.product a b D E)) (just-inj v E p)

weight-erasure : (t : T.Code n) → H.weight t ≡ I.nodes (Raw.erase t)
weight-erasure (T.universe i) = refl
weight-erasure (T.atom (A.base (A.K a b))) = refl
weight-erasure (T.atom (A.base (A.P a b))) = refl
weight-erasure (T.atom (A.base (A.S a b c))) = refl
weight-erasure (T.atom (A.classifier h)) = refl
weight-erasure (T.atom (A.stage s)) = refl
weight-erasure (T.atom (A.I1 a)) = refl
weight-erasure (T.atom (A.I6 a b)) = refl
weight-erasure (T.atom (A.I7 a b)) = refl
weight-erasure (T.atom (A.P3 a b c)) = refl
weight-erasure (T.var i) = refl
weight-erasure (T.application a b D E f x) = cong suc (cong₂ _+_ (weight-erasure f) (weight-erasure x))
  where open import Cubical.Data.Nat using (_+_)

compiled-body-smaller : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (body : T.Code (suc n))
  → H.weight body < H.weight (C.compile cls Γ a D body)
compiled-body-smaller cls Γ a D body = transport
  (λ i → sym (weight-erasure body) i < sym (weight-erasure (C.compile cls Γ a D body)) i)
  (subst (λ t → I.nodes t < I.nodes (Raw.erase (C.compile cls Γ a D body)))
    (I.open-exact (CP.compiles-to-image cls Γ a D body))
    (I.open-smaller (CP.compiles-to-image cls Γ a D body)))
