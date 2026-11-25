{-# OPTIONS --cubical --safe --guardedness #-}
module NominalCodeConstruction where
open import PTSPrelude
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws; collapse)
open import NominalStructure using (code; body)
import NominalStructure
import NominalReindexingCodes as Re
import NominalOperations as N
import NormalizedSubstitution as NS
import BoundedReduction as R
open import FiniteSyntax using (fzero; fsuc)

record Projections (m : Model) : Set where
  open NominalStructure.Structure m
  field
    universe-code : {Γ : Con} (r : Nat) → code (universe {Γ} r) ≡ R.U r
    Pi-code : {Γ : Con} {a b : Nat} (A : Ty Γ a) (B : Ty (ext Γ A) b)
      → code (Pi A B) ≡ R.pi (code A) (code B)
    El-code : {Γ : Con} (r : Nat) (t : Tm Γ) (p : tyOf t ≡ (zero , universe r))
      → code (El r t p) ≡ body t
    q-code : {Γ : Con} {r : Nat} (D : Ty Γ r) → body (q D) ≡ R.var fzero
    wk-images : {Γ : Con} {r : Nat} (D : Ty Γ r)
      → NS.sub-images (N.rawSub (wk D)) ≡ (λ i → R.var (fsuc i))
    lift-wk-images : {Γ : Con} {a r : Nat} (D : Ty Γ r) (T : Ty Γ a)
      → NS.sub-images (N.rawSub (lift (wk D) T)) ≡ (λ i → R.var (R.liftRenaming fsuc i))
    return-q-images : {Γ : Con} {a : Nat} (D : Ty Γ a)
      → NS.sub-images (N.rawSub (single (subTy D (wk D)) (q D) (qGuard D)))
        ≡ (λ i → R.var (collapse i))

construct : (m : Model) → Re.Reindexing m → Projections m → CodeLaws m
construct m action p = record
  { universe-code = Projections.universe-code p
  ; Pi-code = Projections.Pi-code p
  ; El-code = Projections.El-code p
  ; q-code = Projections.q-code p
  ; weaken-code = λ T D → Re.Laws.ty-rename m action (wk D) fsuc (Projections.wk-images p D) T
  ; weaken-body = λ D t → Re.Laws.tm-rename m action (wk D) fsuc (Projections.wk-images p D) t
  ; lift-wk-code = λ D T B → Re.Laws.ty-rename m action (lift (wk D) T) (R.liftRenaming fsuc) (Projections.lift-wk-images p D T) B
  ; return-q-code = λ D B → Re.Laws.ty-rename m action (single (subTy D (wk D)) (q D) (qGuard D)) collapse (Projections.return-q-images p D) B
  }
  where open NominalStructure.Structure m
