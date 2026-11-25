{-# OPTIONS --cubical --safe --guardedness #-}
module NominalModelCodes where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalStructure
open import FiniteSyntax using (Fin; fzero; fsuc)
import NominalOperations as N
import NormalizedModelCoherence as Coherence
import BoundedReduction as R

collapse : ∀ {n} → Fin (suc (suc n)) → Fin (suc n)
collapse i = R.caseFin i fzero (λ j → j)

abstract
  ranked-code-injective : {Γ : N.Con} (X Y : N.RankedTy Γ)
    → code (snd X) ≡ code (snd Y) → X ≡ Y
  ranked-code-injective {Γ} X Y e = cong (N.wrapRanked {Γ})
    (Coherence.ranked-code-injective {N.rawCon Γ} (N.rawRanked X) (N.rawRanked Y) e)

-- Equations of ordinary native code projections. They mention no S template,
-- source interpreter or desired classifier and must be proved by its instance.
record CodeLaws (m : Model) : Set where
  open Structure m
  field
    universe-code : {Γ : Con} (r : Nat) → code (universe {Γ} r) ≡ R.U r
    Pi-code : {Γ : Con} {a b : Nat} (A : Ty Γ a) (B : Ty (ext Γ A) b)
      → code (Pi A B) ≡ R.pi (code A) (code B)
    El-code : {Γ : Con} (r : Nat) (t : Tm Γ) (p : tyOf t ≡ (zero , universe r))
      → code (El r t p) ≡ body t
    q-code : {Γ : Con} {r : Nat} (D : Ty Γ r) → body (q D) ≡ R.var fzero
    weaken-code : {Γ : Con} {a b : Nat} (T : Ty Γ a) (D : Ty Γ b)
      → code (subTy T (wk D)) ≡ R.shift (code T)
    weaken-body : {Γ : Con} {r : Nat} (D : Ty Γ r) (t : Tm Γ)
      → body (subTm t (wk D)) ≡ R.shift (body t)
    lift-wk-code : {Γ : Con} {a b r : Nat} (D : Ty Γ r) (T : Ty Γ a)
      (B : Ty (ext Γ T) b)
      → code (subTy B (lift (wk D) T)) ≡ R.rename (R.liftRenaming fsuc) (code B)
    return-q-code : {Γ : Con} {a b : Nat} (D : Ty Γ a)
      (B : Ty (ext (ext Γ D) (subTy D (wk D))) b)
      → code (subTy B (single (subTy D (wk D)) (q D) (qGuard D)))
        ≡ R.rename collapse (code B)

module Laws (m : Model) (laws : CodeLaws m) where
  open Structure m
  open CodeLaws laws public
  varEl-code : {Γ : Con} (r : Nat) → code (varEl {Γ} r) ≡ R.var fzero
  varEl-code r = El-code r (q (universe r)) (varUType r) ∙ q-code (universe r)
  q-type-code : {Γ : Con} {r : Nat} (D : Ty Γ r)
    → code (snd (tyOf (q D))) ≡ R.shift (code D)
  q-type-code {Γ} D = cong (λ X → code (snd X)) (sndType (id {ext Γ D})) ∙ weaken-code D D
  weaken-type-code : {Γ : Con} {r : Nat} (D : Ty Γ r) (t : Tm Γ)
    → code (snd (tyOf (subTm t (wk D)))) ≡ R.shift (code (snd (tyOf t)))
  weaken-type-code D t = cong (λ X → code (snd X)) (type-sub t (wk D))
    ∙ weaken-code (snd (tyOf t)) D
