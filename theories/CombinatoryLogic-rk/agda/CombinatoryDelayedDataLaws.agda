{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDataLaws where

-- Literal all-child code equations. No typing/equality certificate or
-- native operation participates in these data computations.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedOpening as O
import CombinatoryIntrinsicCertificates as C
import CombinatoryDelayedEvaluation as E
private module Code = A.Syntax A.CatalogueAtom
private variable n m l : Nat

tabulate-at : (m : Nat) (σ : Fin m → Code.Code n) (i : Fin m)
  → C.at (E.tabulate m σ) i ≡ σ i
tabulate-at zero σ ()
tabulate-at (suc m) σ i = St.fin-cases
  (λ i → C.at (E.tabulate (suc m) σ) i ≡ σ i) i refl
  (tabulate-at m (λ i → σ (fsuc i)))

replace-cong : (σ τ : Fin m → Code.Code n) → (∀ i → σ i ≡ τ i)
  → (t : Code.Code m) → O.replace σ t ≡ O.replace τ t
replace-cong σ τ p (Code.universe r) = refl
replace-cong σ τ p (Code.atom h) = refl
replace-cong σ τ p (Code.var i) = p i
replace-cong σ τ p (Code.application a b D F f x) j = Code.application a b
  (replace-cong σ τ p D j) (replace-cong σ τ p F j)
  (replace-cong σ τ p f j) (replace-cong σ τ p x j)

replace-identity : (t : Code.Code n) → O.replace Code.var t ≡ t
replace-identity (Code.universe r) = refl
replace-identity (Code.atom h) = refl
replace-identity (Code.var i) = refl
replace-identity (Code.application a b D F f x) j = Code.application a b
  (replace-identity D j) (replace-identity F j) (replace-identity f j) (replace-identity x j)

replace-compose : (σ : Fin l → Code.Code m) (τ : Fin m → Code.Code n) (t : Code.Code l)
  → O.replace τ (O.replace σ t) ≡ O.replace (λ i → O.replace τ (σ i)) t
replace-compose σ τ (Code.universe r) = refl
replace-compose σ τ (Code.atom h) = refl
replace-compose σ τ (Code.var i) = refl
replace-compose σ τ (Code.application a b D F f x) j = Code.application a b
  (replace-compose σ τ D j) (replace-compose σ τ F j)
  (replace-compose σ τ f j) (replace-compose σ τ x j)

map-at : (σ : Fin m → Code.Code n) (τ : C.Images m l) (i : Fin l)
  → C.at (E.map σ τ) i ≡ O.replace σ (C.at τ i)
map-at σ C.nil ()
map-at σ (C.cons t τ) i = St.fin-cases
  (λ i → C.at (E.map σ (C.cons t τ)) i ≡ O.replace σ (C.at (C.cons t τ) i))
  i refl (map-at σ τ)

action-identity : (t : Code.Code n)
  → O.replace (C.at (E.tabulate n Code.var)) t ≡ t
action-identity {n} t = replace-cong _ Code.var (tabulate-at n Code.var) t ∙ replace-identity t

action-compose : (σ : C.Images n m) (τ : C.Images m l) (t : Code.Code l)
  → O.replace (C.at σ) (O.replace (C.at τ) t) ≡ O.replace (C.at (E.map (C.at σ) τ)) t
action-compose σ τ t = replace-compose (C.at τ) (C.at σ) t
  ∙ replace-cong _ _ (λ i → sym (map-at (C.at σ) τ i)) t
