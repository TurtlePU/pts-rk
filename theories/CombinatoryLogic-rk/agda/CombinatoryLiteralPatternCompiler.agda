{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralPatternCompiler where

-- Pure source data establish the literal-image side of the strong signature.
-- The separately proved source typing/representation must still be retargeted.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
import CatalogueStages as Stages
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryLiteralPatterns as P
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat
open P using (_·_)

constant : (a b : Nat) (D E t : T.Code n)
  → P.erase (C.constant a b D E t)
    ≡ P.atom (A.base (A.K a b)) · P.erase D · P.erase E · P.erase t
constant a b D E t = refl

identity : (a : Nat) (D : T.Code n)
  → P.erase (C.identity a D) ≡ P.atom (A.I1 a) · P.erase D
identity a D = refl

application : (a b c : Nat) (D E F f x : T.Code n)
  → P.erase (C.application a b c D E F f x)
    ≡ P.atom (A.base (A.S a b c)) · P.erase D · P.erase E · P.erase F · P.erase f · P.erase x
application a b c D E F f x = refl

compiles : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n))
  → P.Image (P.erase D) (P.erase (C.compile cls Γ a D t)) (P.erase t)
compiles cls Γ a D (T.universe i) = P.constant zero a (P.universe zero) (P.universe i)
compiles cls Γ a D (T.atom h) = P.constant (A.catalogue-rank h) a
  (P.erase (T.rename (λ ()) (cls h))) (P.atom h)
compiles cls Γ a D (T.var i) = Stages.fin-cases
  (λ i → P.Image (P.erase D) (P.erase (C.compile cls Γ a D (T.var i))) (P.var i)) i
  (P.identity a)
  (λ j → P.constant (fst (Γ j)) a (P.erase (snd (Γ j))) (P.var j))
compiles cls Γ a D (T.application b c E F f x) =
  P.application a b c (P.erase (C.compile cls Γ a D E)) (P.erase (C.compile cls Γ a D F))
    (compiles cls Γ a D f) (compiles cls Γ a D x)
