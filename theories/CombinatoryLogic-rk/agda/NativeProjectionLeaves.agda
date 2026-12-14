{-# OPTIONS --cubical --safe --guardedness #-}
module NativeProjectionLeaves where
open import PTSPrelude
open import NominalStructure using (code; body)
import NominalStructure
import NativeNominalModel as Native
import NominalOperations as N
import NormalizedSubstitution as NS
import BoundedReduction as R
open import FiniteSyntax using (fzero; fsuc)
open NominalStructure.Structure Native.native

universe-code : {Γ : Con} (r : Nat) → code (universe {Γ} r) ≡ R.U r
universe-code r = refl
Pi-code : {Γ : Con} {a b : Nat} (A : Ty Γ a) (B : Ty (ext Γ A) b)
  → code (Pi A B) ≡ R.pi (code A) (code B)
Pi-code A B = refl
El-code : {Γ : Con} (r : Nat) (t : Tm Γ) (p : tyOf t ≡ (zero , universe r))
  → code (El r t p) ≡ body t
El-code r t p = refl
q-code : {Γ : Con} {r : Nat} (D : Ty Γ r) → body (q D) ≡ R.var fzero
q-code D = refl
wk-images : {Γ : Con} {r : Nat} (D : Ty Γ r)
  → NS.sub-images (N.rawSub (wk D)) ≡ (λ i → R.var (fsuc i))
wk-images D = refl
