{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotatedBracketProofs where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as B
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryPrefixReannotation as P
import CombinatoryPrefixReannotationErasure as E
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
import DependentCombinatoryMachine as M
import NativeAlgebra as N
import BoundedReduction as R
open I using (_·_)
private module T = A.Syntax A.CatalogueAtom
private variable n m : Nat

atom-rename : (ρ : Fin n → Fin m) (h : A.CatalogueAtom)
  → I.rename ρ (Raw.atom-code h) ≡ Raw.atom-code h
atom-rename ρ (A.base (A.K a b)) = refl
atom-rename ρ (A.base (A.P a b)) = refl
atom-rename ρ (A.base (A.S a b c)) = refl
atom-rename ρ (A.classifier h) = refl
atom-rename ρ (A.stage s) = refl
atom-rename ρ (A.I1 a) = refl
atom-rename ρ (A.I6 a b) = refl
atom-rename ρ (A.I7 a b) = refl
atom-rename ρ (A.P3 a b c) = refl

erase-rename : (ρ : Fin n → Fin m) (t : T.Code n)
  → Raw.erase (T.rename ρ t) ≡ I.rename ρ (Raw.erase t)
erase-rename ρ (T.universe i) = refl
erase-rename ρ (T.atom h) = sym (atom-rename ρ h)
erase-rename ρ (T.var i) = refl
erase-rename ρ (T.application a b D E f x) = cong₂ _·_ (erase-rename ρ f) (erase-rename ρ x)

constant-erase : (a b : Nat) (D E t : T.Code n)
  → Raw.erase (C.constant a b D E t) ≡ I.atom (M.k a b) · Raw.erase D · Raw.erase E · Raw.erase t
constant-erase a b D E t = E.annotated-erase (P.original (B.K a b))
  (P.snoc (P.snoc (P.snoc P.empty D) E) t) (1 , refl)

identity-erase : (a : Nat) (D : T.Code n)
  → Raw.erase (C.identity a D) ≡ I.identity-atom a · Raw.erase D
identity-erase a D = E.annotated-erase (P.original (B.I1 a)) (P.snoc P.empty D) (1 , refl)

application-erase : (a b c : Nat) (D E F f x : T.Code n)
  → Raw.erase (C.application a b c D E F f x)
    ≡ I.atom (M.s a b c) · Raw.erase D · Raw.erase E · Raw.erase F · Raw.erase f · Raw.erase x
application-erase a b c D E F f x = E.annotated-erase (P.original (B.S a b c))
  (P.snoc (P.snoc (P.snoc (P.snoc (P.snoc P.empty D) E) F) f) x) (1 , refl)

compile-erase : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n))
  → Raw.erase (C.compile cls Γ a D t) ≡ Raw.compile cls Γ a (Raw.erase D) t
compile-erase cls Γ a D (T.universe i) = constant-erase zero a (T.universe zero) D (T.universe i)
compile-erase cls Γ a D (T.atom h) =
  constant-erase (A.catalogue-rank h) a (T.rename (λ ()) (cls h)) D (T.atom h)
  ∙ cong (λ T → I.atom (M.k (A.catalogue-rank h) a) · T · Raw.erase D · Raw.atom-code h)
      (erase-rename (λ ()) (cls h))
compile-erase cls Γ a D (T.var i) = N.fin-cases
  (λ i → Raw.erase (C.compile cls Γ a D (T.var i)) ≡ Raw.compile cls Γ a (Raw.erase D) (T.var i)) i
  (identity-erase a D)
  (λ j → constant-erase (fst (Γ j)) a (snd (Γ j)) D (T.var j))
compile-erase cls Γ a D (T.application b c E F f x) =
  application-erase a b c D (C.compile cls Γ a D E) (C.compile cls Γ a D F)
    (C.compile cls Γ a D f) (C.compile cls Γ a D x)
  ∙ λ i → I.atom (M.s a b c) · Raw.erase D · compile-erase cls Γ a D E i
    · compile-erase cls Γ a D F i · compile-erase cls Γ a D f i · compile-erase cls Γ a D x i

compiles-to-image : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n))
  → I.Image (Raw.erase D) (Raw.erase (C.compile cls Γ a D t)) (Raw.erase t)
compiles-to-image cls Γ a D t =
  subst (λ f → I.Image (Raw.erase D) f (Raw.erase t)) (sym (compile-erase cls Γ a D t))
    (Raw.compiles-to-image cls Γ a (Raw.erase D) t)
