{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCatalogueSplit where

-- Literal source splitting immediately before any fixed telescope domain.
-- Constructing the suffix recursively keeps its context exact; the final
-- numeric lemma aligns the pure annotator's suffix-rank label.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import StrongCombinatory hiding (done; step)
import CatalogueStages as St
open import CombinatoryCatalogueClosure using (piRanked)
open Catalogue using (Telescope; done; step; end; fold; domain-telescope; domain-type)

private variable Γ : Con

suffix-zero : ∀ {n} (rs : St.Ranks n) (r : Nat) → St.suffix-rank rs r fzero ≡ St.product-rank rs r
suffix-zero St.[] r = refl
suffix-zero (a St.∷ rs) r = refl

after-rank : ∀ {n} → St.Ranks n → Nat → Fin n → Nat
after-rank St.[] r ()
after-rank (a St.∷ rs) r j = St.fin-cases (λ _ → Nat) j (St.product-rank rs r) (after-rank rs r)

after-rank-exact : ∀ {n} (rs : St.Ranks n) (r : Nat) (j : Fin n)
  → after-rank rs r j ≡ St.suffix-rank rs r (fsuc j)
after-rank-exact St.[] r ()
after-rank-exact (a St.∷ rs) r j = St.fin-cases
  (λ j → after-rank (a St.∷ rs) r j ≡ St.suffix-rank (a St.∷ rs) r (fsuc j)) j
  (sym (suffix-zero rs r)) (after-rank-exact rs r)

after-domain : ∀ {n r} {rs : St.Ranks n} (T : Telescope Γ rs) (D : Ty (end T) r) (j : Fin n)
  → Ty (ext (end (domain-telescope T j)) (domain-type T j)) (after-rank rs r j)
after-domain done D ()
after-domain {r = r} {rs = a St.∷ rs} (step A T) D j = St.fin-cases
  (λ j → Ty (ext (end (domain-telescope (step A T) j)) (domain-type (step A T) j))
    (after-rank (a St.∷ rs) r j)) j (fold T D) (after-domain T D)

fold-domain-split : ∀ {n r} {rs : St.Ranks n} (T : Telescope Γ rs) (D : Ty (end T) r) (j : Fin n)
  → PathP (λ _ → RankedTy Γ) (St.product-rank rs r , fold T D)
     (St.product-rank (St.domain-prefix-ranks rs j)
        (max (suc (St.domain-rank rs j)) (after-rank rs r j)) ,
      fold (domain-telescope T j) (Pi (domain-type T j) (after-domain T D j)))
fold-domain-split done D ()
fold-domain-split {Γ = Γ} {r = r} {rs = a St.∷ rs} (step A T) D j = St.fin-cases
  (λ j → PathP (λ _ → RankedTy Γ) (St.product-rank (a St.∷ rs) r , fold (step A T) D)
     (St.product-rank (St.domain-prefix-ranks (a St.∷ rs) j)
        (max (suc (St.domain-rank (a St.∷ rs) j)) (after-rank (a St.∷ rs) r j)) ,
      fold (domain-telescope (step A T) j)
        (Pi (domain-type (step A T) j) (after-domain (step A T) D j)))) j
  refl (λ q → cong (piRanked A) (fold-domain-split T D q))

open import Cubical.Foundations.Prelude using (subst-filler)
open import CombinatoryCatalogueClosure using (cutType)
open import CombinatoryPrefixReannotation using (last-index)

suffix-last : ∀ {n} (rs : St.Ranks n) (r : Nat)
  → St.suffix-rank rs r (last-index n) ≡ r
suffix-last St.[] r = refl
suffix-last (a St.∷ rs) r = suffix-last rs r

cut-zero : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs) (d : Nat)
  → cutType T fzero d ≡ (zero , U d)
cut-zero done d = refl
cut-zero (step A T) d = refl

cut-full : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs) (d : Nat)
  → PathP (λ _ → RankedTy Γ) (cutType T (last-index n) d)
    (St.product-rank rs zero , fold T (U d))
cut-full done d = refl
cut-full (step A T) d = cong (piRanked A) (cut-full T d)

cut-domain-split : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs) (j : Fin n) (d : Nat)
  → PathP (λ _ → RankedTy Γ) (cutType T (fsuc j) d)
    (St.product-rank (St.domain-prefix-ranks rs j) (suc (St.domain-rank rs j)) ,
      fold (domain-telescope T j) (Pi (domain-type T j) (U d)))
cut-domain-split done ()
cut-domain-split {Γ = Γ} {rs = a St.∷ rs} (step A T) j d = St.fin-cases
  (λ j → PathP (λ _ → RankedTy Γ) (cutType (step A T) (fsuc j) d)
    (St.product-rank (St.domain-prefix-ranks (a St.∷ rs) j) (suc (St.domain-rank (a St.∷ rs) j)) ,
      fold (domain-telescope (step A T) j) (Pi (domain-type (step A T) j) (U d)))) j
  (cong (piRanked A) (cut-zero T d))
  (λ q → cong (piRanked A) (cut-domain-split T q d))

after-domain-exact : ∀ {n r} {rs : St.Ranks n} (T : Telescope Γ rs) (D : Ty (end T) r) (j : Fin n)
  → Ty (ext (end (domain-telescope T j)) (domain-type T j)) (St.suffix-rank rs r (fsuc j))
after-domain-exact {r = r} {rs = rs} T D j =
  subst (Ty (ext (end (domain-telescope T j)) (domain-type T j)))
    (after-rank-exact rs r j) (after-domain T D j)

fold-domain-split-exact : ∀ {n r} {rs : St.Ranks n} (T : Telescope Γ rs) (D : Ty (end T) r) (j : Fin n)
  → PathP (λ _ → RankedTy Γ) (St.product-rank rs r , fold T D)
    (St.product-rank (St.domain-prefix-ranks rs j)
        (max (suc (St.domain-rank rs j)) (St.suffix-rank rs r (fsuc j))) ,
      fold (domain-telescope T j) (Pi (domain-type T j) (after-domain-exact T D j)))
fold-domain-split-exact {r = r} {rs = rs} T D j = fold-domain-split T D j ∙ λ i →
  St.product-rank (St.domain-prefix-ranks rs j) (max (suc (St.domain-rank rs j)) (after-rank-exact rs r j i)) ,
  fold (domain-telescope T j) (Pi (domain-type T j)
    (subst-filler (Ty (ext (end (domain-telescope T j)) (domain-type T j)))
      (after-rank-exact rs r j) (after-domain T D j) i))
