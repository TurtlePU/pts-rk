{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralPatternInterpretation where

-- The source signature only imports the pure pattern grammar. This separate
-- proof maps precisely those patterns to the existing native-sound images.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
import CombinatoryLiteralPatterns as P
import CombinatoryAnnotatedCode as A
import CombinatoryRawBracket as Raw
import CombinatoryAnnotatedBracketProofs as Bracket
import DependentBracketImages as I
import DependentCombinatoryMachine as M
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

code : P.Code n → I.Code n
code (P.universe i) = I.atom (M.universe i)
code (P.atom h) = Raw.atom-code h
code (P.var i) = I.var i
code (P._·_ f x) = I._·_ (code f) (code x)

rename : (ρ : Fin m → Fin n) (t : P.Code m)
  → code (P.rename ρ t) ≡ I.rename ρ (code t)
rename ρ (P.universe i) = refl
rename ρ (P.atom h) = sym (Bracket.atom-rename ρ h)
rename ρ (P.var i) = refl
rename ρ (P._·_ f x) = cong₂ I._·_ (rename ρ f) (rename ρ x)

erase : (t : T.Code n) → code (P.erase t) ≡ Raw.erase t
erase (T.universe i) = refl
erase (T.atom h) = refl
erase (T.var i) = refl
erase (T.application a b D E f x) = cong₂ I._·_ (erase f) (erase x)

image : {D f : P.Code n} {b : P.Code (suc n)}
  → P.Image D f b → I.Image (code D) (code f) (code b)
image (P.identity a) = I.identity a
image {D = D} (P.constant r a T t) =
  subst (I.Image (code D) (I.atom (M.k r a) I.· code T I.· code D I.· code t))
    (sym (rename fsuc t)) (I.constant r a (code T) (code t))
image (P.application a b c B C p q) =
  I.application a b c (code B) (code C) (image p) (image q)

annotated-image : {D f : T.Code n} {b : T.Code (suc n)}
  → P.Image (P.erase D) (P.erase f) (P.erase b)
  → I.Image (Raw.erase D) (Raw.erase f) (Raw.erase b)
annotated-image {D = D} {f} {b} p =
  subst (λ endpoints → I.Image (fst endpoints) (fst (snd endpoints)) (snd (snd endpoints)))
    (λ i → erase D i , erase f i , erase b i) (image p)
