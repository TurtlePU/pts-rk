{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotatedOpeningProofs where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (just)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedOpening as O
import CatalogueStages as St
private module T = A.Syntax A.CatalogueAtom
private variable n m : Nat

open import CombinatoryAnnotatedOpeningLaws public

import CombinatoryRawBracket as Raw
import CombinatoryAnnotatedBracketProofs as Proof
import DependentBracketImages as I
import BoundedReduction as R
import NativeTyping as Native
import NativePreservation as Preservation
import DependentStrongImages as Strong
import DependentNeutralSubstitution as Neutral
open import Cubical.Data.Nat.Order using (_<_)

atom-replace : (σ : Fin m → I.Code n) (h : A.CatalogueAtom)
  → I.replace σ (Raw.atom-code h) ≡ Raw.atom-code h
atom-replace σ (A.base (A.K a b)) = refl
atom-replace σ (A.base (A.P a b)) = refl
atom-replace σ (A.base (A.S a b c)) = refl
atom-replace σ (A.classifier h) = refl
atom-replace σ (A.stage s) = refl
atom-replace σ (A.I1 a) = refl
atom-replace σ (A.I6 a b) = refl
atom-replace σ (A.I7 a b) = refl
atom-replace σ (A.P3 a b c) = refl

erase-replace : (σ : Fin m → T.Code n) (t : T.Code m)
  → Raw.erase (O.replace σ t) ≡ I.replace (λ i → Raw.erase (σ i)) (Raw.erase t)
erase-replace σ (T.universe i) = refl
erase-replace σ (T.atom h) = sym (atom-replace (λ i → Raw.erase (σ i)) h)
erase-replace σ (T.var i) = refl
erase-replace σ (T.application a b D E f x) =
  cong₂ I._·_ (erase-replace σ f) (erase-replace σ x)

erase-single : (x : T.Code n) (i : Fin (suc n))
  → Raw.erase (O.single x i) ≡ I.single (Raw.erase x) i
erase-single x i = St.fin-cases
  (λ i → Raw.erase (O.single x i) ≡ I.single (Raw.erase x) i) i refl (λ _ → refl)

opening-smaller : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n))
  → I.nodes (Raw.erase (O.open-code (C.compile cls Γ a D t)))
    < I.nodes (Raw.erase (C.compile cls Γ a D t))
opening-smaller cls Γ a D t = subst (λ b → I.nodes b < I.nodes (Raw.erase (C.compile cls Γ a D t)))
  (I.open-exact image ∙ cong Raw.erase (sym (open-compile cls Γ a D t))) (I.open-smaller image)
  where image = Proof.compiles-to-image cls Γ a D t

apply-erase : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n)) (x : T.Code n)
  → Raw.erase (O.apply (C.compile cls Γ a D t) x)
    ≡ I.apply-image (Proof.compiles-to-image cls Γ a D t) (Raw.erase x)
apply-erase cls Γ a D t x =
  erase-replace (O.single x) (O.open-code (C.compile cls Γ a D t))
  ∙ cong₂ I.replace (funExt (erase-single x))
    (cong Raw.erase (open-compile cls Γ a D t) ∙ sym (I.open-exact image))
  where image = Proof.compiles-to-image cls Γ a D t

apply-sound : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n)) (x : T.Code n)
  → R.Steps (R.app (I.expand (Raw.erase (C.compile cls Γ a D t))) (I.expand (Raw.erase x)))
    (I.expand (Raw.erase (O.apply (C.compile cls Γ a D t) x)))
apply-sound cls Γ a D t x = subst (R.Steps _)
  (cong I.expand (sym (apply-erase cls Γ a D t x)))
  (I.apply-sound (Proof.compiles-to-image cls Γ a D t) (Raw.erase x))

apply-typed : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n)) (x : T.Code n)
  {Δ : Native.Context n} {T : Native.Term n} → Native.WellFormed Δ
  → Native.Typ Δ (R.app (I.expand (Raw.erase (C.compile cls Γ a D t))) (I.expand (Raw.erase x))) T
  → Native.Typ Δ (I.expand (Raw.erase (O.apply (C.compile cls Γ a D t) x))) T
apply-typed cls Γ a D t x wf h = Preservation.subject-reductions wf h (apply-sound cls Γ a D t x)

apply-neutral : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n)) (x : T.Code n)
  → Strong.Strong (Raw.erase t) → Strong.Neutral (Raw.erase x)
  → Strong.Strong (Raw.erase (O.apply (C.compile cls Γ a D t) x))
apply-neutral cls Γ a D t x nt nx = subst Strong.Strong
  (sym (apply-erase cls Γ a D t x))
  (Neutral.apply-neutral (Proof.compiles-to-image cls Γ a D t) nt nx)
