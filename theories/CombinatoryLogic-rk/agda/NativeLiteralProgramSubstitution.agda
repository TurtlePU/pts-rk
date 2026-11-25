{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralProgramSubstitution where

open import PTSPrelude
open import FiniteSyntax using (Fin)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R
private variable n m : Nat

replace : (Fin m → P.Code n) → P.Code m → P.Code n
replace σ (P.universe r) = P.universe r
replace σ (P.atom h) = P.atom h
replace σ (P.free i) = σ i
replace σ (P.apply f x) = P.apply (replace σ f) (replace σ x)

atom-replace : (σ : Fin m → N.Term n) (h : At.Label)
  → R.replace σ (At.subject h) ≡ At.subject h
atom-replace σ (At.P1 a b) = refl
atom-replace σ (At.P2 a b c) = refl
atom-replace σ (At.P3 a b c) = refl
atom-replace σ (At.P4 a b) = refl
atom-replace σ (At.P5 a b) = refl
atom-replace σ (At.P6 a b) = refl
atom-replace σ (At.P7 a b c) = refl
atom-replace σ (At.P8 a b c) = refl
atom-replace σ (At.P9 a b c) = refl
atom-replace σ (At.P10 a b c) = refl
atom-replace σ (At.P11 a b c) = refl
atom-replace σ (At.I1 a) = refl
atom-replace σ (At.I2 a) = refl
atom-replace σ (At.I3 a) = refl
atom-replace σ (At.I4 a) = refl
atom-replace σ (At.I5 a b) = refl
atom-replace σ (At.I6 a b) = refl
atom-replace σ (At.I7 a b) = refl
atom-replace σ (At.K1 a b) = refl
atom-replace σ (At.K2 a b) = refl
atom-replace σ (At.K3 a b) = refl
atom-replace σ (At.K4 a b) = refl
atom-replace σ (At.K5 a b) = refl
atom-replace σ (At.K6 a b) = refl
atom-replace σ (At.K7 a b c) = refl
atom-replace σ (At.K8 a b c) = refl
atom-replace σ (At.K9 a b c) = refl
atom-replace σ (At.K10 a b c) = refl
atom-replace σ (At.K11 a b c) = refl
atom-replace σ (At.K12 a b c) = refl
atom-replace σ (At.K13 a b c) = refl
atom-replace σ (At.K14 a b c) = refl
atom-replace σ (At.K15 a b c) = refl
atom-replace σ (At.K16 a b c) = refl
atom-replace σ (At.K17 a b c) = refl
atom-replace σ (At.K18 a b c) = refl
atom-replace σ (At.S1 a b c d) = refl
atom-replace σ (At.S2 a b c d) = refl
atom-replace σ (At.S3 a b c d) = refl
atom-replace σ (At.S4 a b c d) = refl
atom-replace σ (At.S5 a b c d) = refl
atom-replace σ (At.S6 a b c d) = refl
atom-replace σ (At.S7 a b c d) = refl
atom-replace σ (At.S8 a b c d) = refl
atom-replace σ (At.S9 a b c d) = refl
atom-replace σ (At.S10 a b c d) = refl
atom-replace σ (At.S11 a b c d) = refl
atom-replace σ (At.S12 a b c d) = refl
atom-replace σ (At.S13 a b c d) = refl
atom-replace σ (At.S14 a b c d) = refl
atom-replace σ (At.S15 a b c d) = refl
atom-replace σ (At.S16 a b c d) = refl
atom-replace σ (At.S17 a b c d) = refl
atom-replace σ (At.S18 a b c d) = refl
atom-replace σ (At.S19 a b c d) = refl
atom-replace σ (At.S20 a b c d) = refl
atom-replace σ (At.S21 a b c d) = refl
atom-replace σ (At.S22 a b c d) = refl
atom-replace σ (At.S23 a b c d) = refl
atom-replace σ (At.S24 a b c d) = refl
atom-replace σ (At.S25 a b c d) = refl
atom-replace σ (At.S26 a b c d) = refl
atom-replace σ (At.S27 a b c d) = refl
atom-replace σ (At.S28 a b c d) = refl
atom-replace σ (At.S29 a b c d) = refl
atom-replace σ (At.S30 a b c d) = refl

expand-replace : (σ : Fin m → P.Code n) (t : P.Code m)
  → R.replace (λ i → P.expand (σ i)) (P.expand t) ≡ P.expand (replace σ t)
expand-replace σ (P.universe r) = refl
expand-replace σ (P.atom h) = atom-replace (λ i → P.expand (σ i)) h
expand-replace σ (P.free i) = refl
expand-replace σ (P.apply f x) = cong₂ R.app (expand-replace σ f) (expand-replace σ x)

typed : {Γ : N.Context m} {Δ : N.Context n} (σ : Fin m → P.Code n)
  → Sub.TypedSub Γ Δ (λ i → P.expand (σ i))
  → {t : P.Code m} {T : N.Term m} → N.Typ Γ (P.expand t) T
  → N.Typ Δ (P.expand (replace σ t)) (R.replace (λ i → P.expand (σ i)) T)
typed σ h {t} p = subst (λ v → N.Typ _ v _) (expand-replace σ t) (Sub.typed-replace h p)


steps : (σ : Fin m → N.Term n) {t u : N.Term m}
  → R.Steps t u → R.Steps (R.replace σ t) (R.replace σ u)
steps σ R.done = R.done
steps σ (R.next p ps) = R.next (A.step-replace σ p) (steps σ ps)
