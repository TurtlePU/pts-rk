{-# OPTIONS --cubical --safe --guardedness #-}
module NominalTelescopeReadout where

-- Full ordinary target telescope readout, including its independently sorted
-- tail. The bounded residual operation follows the same finite prefix data.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import NominalModel using (Model)
open import NominalStructure using (code)
import NominalStructure
import NominalStageTelescope as Tel
import NominalModelCodes as Codes
import NominalOperations as N
import NormalizedNaturalModel as Native
import NativeCatalogueTelescope as Raw
import CatalogueStages as St
import BoundedReduction as R

-- Retain exactly the exposed domains and fold the remaining Pi telescope
-- into its tail. This keeps all scopes literal, without an index cast.
residual : ∀ {m n r} {rs : St.Ranks n} (ts : Raw.Telescope m rs r) (e : Fin (suc n))
  → Raw.Telescope m (St.take-ranks rs e) (St.suffix-rank rs r e)
residual {r = r} (Raw.end D) e = St.fin-cases
  (λ e → Raw.Telescope _ (St.take-ranks St.[] e) (St.suffix-rank St.[] r e)) e (Raw.end D) (λ ())
residual {r = r} (Raw.bind {a = a} {rs = rs} A ts) e = St.fin-cases
  (λ e → Raw.Telescope _ (St.take-ranks (a St.∷ rs) e) (St.suffix-rank (a St.∷ rs) r e)) e
  (Raw.end (R.pi A (Raw.term ts))) (λ q → Raw.bind A (residual ts q))

-- Evaluate only the final tail under the explicit supplied tuple. This is
-- simultaneous raw replacement, not normalization or a semantic oracle.
instantiate-tail : ∀ {m n k r} {rs : St.Ranks k} → Raw.Telescope m rs r
  → (Fin m → R.Raw Nat n) → (Fin k → R.Raw Nat n) → R.Raw Nat n
instantiate-tail (Raw.end D) σ xs = R.replace σ D
instantiate-tail (Raw.bind A ts) σ xs = instantiate-tail ts (Raw.plug σ (xs fzero)) (λ i → xs (fsuc i))

remaining-as-tail : ∀ {m n k r} {rs : St.Ranks k} (ts : Raw.Telescope m rs r) (e : Fin (suc k))
  (σ : Fin m → R.Raw Nat n) (xs : Fin (St.index e) → R.Raw Nat n)
  → instantiate-tail (residual ts e) σ xs ≡ Raw.remaining ts e σ xs
remaining-as-tail {r = r} (Raw.end D) e σ = St.fin-cases
  (λ e → (xs : Fin (St.index e) → R.Raw Nat _) → instantiate-tail (residual (Raw.end {r = r} D) e) σ xs
    ≡ Raw.remaining (Raw.end {r = r} D) e σ xs) e (λ xs → refl) (λ ())
remaining-as-tail (Raw.bind {a = a} A ts) e σ = St.fin-cases
  (λ e → (xs : Fin (St.index e) → R.Raw Nat _) → instantiate-tail (residual (Raw.bind {a = a} A ts) e) σ xs
    ≡ Raw.remaining (Raw.bind {a = a} A ts) e σ xs) e (λ xs → refl)
  (λ q xs → remaining-as-tail ts q (Raw.plug σ (xs fzero)) (λ i → xs (fsuc i)))

module Telescope (model : Model) where
  open NominalStructure.Structure model
  open Tel.Telescope model

  read : ∀ {Γ n r} {rs : St.Ranks n} (ts : Tel Γ rs) → Ty (end ts) r
    → Raw.Telescope (Native.length (N.rawCon Γ)) rs r
  read done D = Raw.end (code D)
  read (step A ts) D = Raw.bind (code A) (read ts D)

  remaining : ∀ {Γ n r} {rs : St.Ranks n} (ts : Tel Γ rs) (D : Ty (end ts) r)
    (e : Fin (suc n)) → Ty (end (prefix ts e)) (St.suffix-rank rs r e)
  remaining {r = r} done D e = St.fin-cases
    (λ e → Ty (end (prefix done e)) (St.suffix-rank St.[] r e)) e D (λ ())
  remaining {r = r} (step {a = a} {rs = rs} A ts) D e = St.fin-cases
    (λ e → Ty (end (prefix (step A ts) e)) (St.suffix-rank (a St.∷ rs) r e)) e
    (Pi A (fold ts D)) (remaining ts D)

  domain-type : ∀ {Γ n} {rs : St.Ranks n} (ts : Tel Γ rs) (j : Fin n)
    → Ty (end (domain ts j)) (St.domain-rank rs j)
  domain-type done ()
  domain-type (step {a = a} {rs = rs} A ts) j = St.fin-cases
    (λ j → Ty (end (domain (step A ts) j)) (St.domain-rank (a St.∷ rs) j)) j A (domain-type ts)

  module Agreement (laws : Codes.CodeLaws model) where
    open Codes.CodeLaws laws
    private module Old = Tel.Agreement model laws
    abstract
      fold-code : ∀ {Γ n r} {rs : St.Ranks n} (ts : Tel Γ rs) (D : Ty (end ts) r)
        → code (fold ts D) ≡ Raw.term (read ts D)
      fold-code done D = refl
      fold-code (step A ts) D = Pi-code A (fold ts D) ∙ cong (R.pi (code A)) (fold-code ts D)

      prefix-code : ∀ {Γ n r} {rs : St.Ranks n} (ts : Tel Γ rs) (D : Ty (end ts) r)
        (e : Fin (suc n)) (d : Nat) → read (prefix ts e) (universe d) ≡ Raw.cut (read ts D) e d
      prefix-code {r = r} done D e d = St.fin-cases
        (λ e → read (prefix done e) (universe d) ≡ Raw.cut (read done D) e d) e
        (cong Raw.end (universe-code d)) (λ ())
      prefix-code (step {a = a} A ts) D e d = St.fin-cases
        (λ e → read (prefix (step {a = a} A ts) e) (universe d) ≡ Raw.cut (read (step A ts) D) e d) e
        (cong Raw.end (universe-code d)) (λ q → cong (Raw.bind (code A)) (prefix-code ts D q d))

      domain-code : ∀ {Γ n r} {rs : St.Ranks n} (ts : Tel Γ rs) (D : Ty (end ts) r)
        (j : Fin n) → read (domain ts j) (domain-type ts j) ≡ Raw.domain-telescope (read ts D) j
      domain-code done D ()
      domain-code (step {a = a} A ts) D j = St.fin-cases
        (λ j → read (domain (step {a = a} A ts) j) (domain-type (step A ts) j)
          ≡ Raw.domain-telescope (read (step A ts) D) j) j refl
        (λ q → cong (Raw.bind (code A)) (domain-code ts D q))

      remaining-code : ∀ {Γ n r} {rs : St.Ranks n} (ts : Tel Γ rs) (D : Ty (end ts) r)
        (e : Fin (suc n)) → read (prefix ts e) (remaining ts D e) ≡ residual (read ts D) e
      remaining-code {r = r} done D e = St.fin-cases
        (λ e → read (prefix done e) (remaining done D e) ≡ residual (read done D) e) e refl (λ ())
      remaining-code (step {a = a} A ts) D e = St.fin-cases
        (λ e → read (prefix (step {a = a} A ts) e) (remaining (step A ts) D e)
          ≡ residual (read (step A ts) D) e) e
        (cong Raw.end (fold-code (step A ts) D))
        (λ q → cong (Raw.bind (code A)) (remaining-code ts D q))
