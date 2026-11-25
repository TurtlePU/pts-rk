{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedTotalDecoder where

-- A total semantic operation on the existing native normal carriers.  A valid
-- universe code is decoded by the original El; every other input returns a
-- fixed, originally typed product tower.  No source guard is an argument.
open import PTSPrelude
open import BoundedReduction using (U; pi; Normal)
import NativeTyping as T
import NativeCertificates as Certificates
import NormalizedNaturalModel as M
import NormalizedFamilies as F
import NormalizedInference as I
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁)

-- The fallback is a genuine inhabitant of the requested original sort, for
-- every context and rank.  Its construction uses only universe and product.
tower : {n : Nat} → Nat → T.Term n
tower zero = U zero
tower (suc r) = pi (tower r) (U zero)

tower-normal : {n : Nat} (r : Nat) → Normal (tower {n} r)
tower-normal zero = tt
tower-normal (suc r) = tower-normal r , tt

tower-typed : {n : Nat} (Γ : T.Context n) (r : Nat)
  → T.Typ Γ (tower r) (U r)
tower-typed Γ zero = T.universe zero
tower-typed Γ (suc r) = T.product (tower-typed Γ r) (T.universe zero)

fallback : {Γ : M.Con} (r : Nat) → M.Ty Γ r
fallback {Γ} r = F.normal-at (tower r) (tower-normal r)
  ∣ tower-typed (M.context Γ) r ∣₁

guard? : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
  → Dec (M.tyOf {Γ} t ≡ (zero , M.universe {Γ} r))
guard? {Γ} r t with discreteℕ (fst (M.tyOf {Γ} t)) zero
  | Certificates.term-discrete (F.term (snd (M.tyOf {Γ} t))) (U r)
... | yes a | yes b = yes (M.ranked-path {Γ = Γ}
  {A = M.tyOf {Γ} t} {B = zero , M.universe {Γ} r} (cong₂ _,_ a b))
... | no bad | _ = no (λ p → bad (cong fst p))
... | _ | no bad = no (λ p → bad (cong (λ X → F.term (snd X)) p))

decode : {Γ : M.Con} (r : Nat) → M.Tm Γ → M.Ty Γ r
decode {Γ} r t with guard? {Γ} r t
... | yes p = M.El {Γ} r t p
... | no _ = fallback {Γ} r

abstract
  agrees : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
    (p : M.tyOf {Γ} t ≡ (zero , M.universe {Γ} r))
    → decode {Γ} r t ≡ M.El {Γ} r t p
  agrees {Γ} r t p with guard? {Γ} r t
  ... | yes q = cong (M.El {Γ} r t) (M.rankedSet {Γ} _ _ q p)
  ... | no bad = rec (bad p)

  body-agrees : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
    (p : M.tyOf {Γ} t ≡ (zero , M.universe {Γ} r))
    → F.term (decode {Γ} r t) ≡ I.body t
  body-agrees {Γ} r t p = cong F.term (agrees {Γ} r t p)

-- Both the ordinary branch and the fallback retain the original Typ judgment.
decode-typed : {Γ : M.Con} (r : Nat) (t : M.Tm Γ)
  → ∥ T.Typ (M.context Γ) (F.term (decode {Γ} r t)) (U r) ∥₁
decode-typed {Γ} r t = F.typed (decode {Γ} r t)
