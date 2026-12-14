{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCatalogueClosure where

-- Source closure of the finite table under taking classifiers. These are
-- equalities of original source telescopes, including their rank indices.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import StrongCombinatory hiding (done; step)
import CatalogueStages as St
open Catalogue using (Telescope; done; step; end; prefix; fold; domain-telescope)

private variable Γ : Con

cutType : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs)
  → Fin (suc n) → Nat → RankedTy Γ
cutType {rs = rs} T k d = St.prefix-rank rs k , fold (prefix T k) (U d)

piRanked : ∀ {a} (A : Ty Γ a) → RankedTy (ext Γ A) → RankedTy Γ
piRanked {a = a} A (r , D) = max (suc a) r , Pi A D

cut-compose : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs)
  (k : Fin (suc n)) (e : Fin (suc (St.index k))) (d : Nat)
  → cutType (prefix T k) e d ≡ cutType T (St.prefix-index k e) d
cut-compose done k = St.fin-cases
  (λ k → (e : Fin (suc (St.index k))) (d : Nat)
    → cutType (prefix done k) e d ≡ cutType done (St.prefix-index k e) d) k
  (λ e d → St.fin-cases (λ e → cutType done e d ≡ (zero , U d)) e refl (λ ())) (λ ())
cut-compose (step A T) k = St.fin-cases
  (λ k → (e : Fin (suc (St.index k))) (d : Nat)
    → cutType (prefix (step A T) k) e d ≡ cutType (step A T) (St.prefix-index k e) d) k
  (λ e d → St.fin-cases (λ e → cutType done e d ≡ (zero , U d)) e refl (λ ()))
  (λ j e d → St.fin-cases
    (λ e → cutType (prefix (step A T) (fsuc j)) e d
      ≡ cutType (step A T) (St.prefix-index (fsuc j) e) d) e
    refl (λ q → cong (piRanked A) (cut-compose T j q d)))

domain-cut : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs)
  (j : Fin n) (e : Fin (suc (St.index j))) (d : Nat)
  → cutType (domain-telescope T j) e d ≡ cutType T (St.domain-prefix-index j e) d
domain-cut done ()
domain-cut (step A T) j = St.fin-cases
  (λ j → (e : Fin (suc (St.index j))) (d : Nat)
    → cutType (domain-telescope (step A T) j) e d
      ≡ cutType (step A T) (St.domain-prefix-index j e) d) j
  (λ e d → St.fin-cases (λ e → cutType done e d ≡ (zero , U d)) e refl (λ ()))
  (λ q e d → St.fin-cases
    (λ e → cutType (domain-telescope (step A T) (fsuc q)) e d
      ≡ cutType (step A T) (St.domain-prefix-index (fsuc q) e) d) e
    refl (λ u → cong (piRanked A) (domain-cut T q u d)))

-- The corresponding context equalities let a real tuple be reused for
-- metadata heads whose classifier is a nested prefix of the same telescope.
prefix-context-compose : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs)
  (k : Fin (suc n)) (e : Fin (suc (St.index k)))
  → end (prefix (prefix T k) e) ≡ end (prefix T (St.prefix-index k e))
prefix-context-compose done k = St.fin-cases
  (λ k → (e : Fin (suc (St.index k)))
    → end (prefix (prefix done k) e) ≡ end (prefix done (St.prefix-index k e))) k
  (λ e → St.fin-cases (λ e → end (prefix done e) ≡ _) e refl (λ ())) (λ ())
prefix-context-compose (step A T) k = St.fin-cases
  (λ k → (e : Fin (suc (St.index k)))
    → end (prefix (prefix (step A T) k) e)
      ≡ end (prefix (step A T) (St.prefix-index k e))) k
  (λ e → St.fin-cases (λ e → end (prefix done e) ≡ _) e refl (λ ()))
  (λ j e → St.fin-cases
    (λ e → end (prefix (prefix (step A T) (fsuc j)) e)
      ≡ end (prefix (step A T) (St.prefix-index (fsuc j) e))) e
    refl (prefix-context-compose T j))

domain-context-compose : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs)
  (j : Fin n) (e : Fin (suc (St.index j)))
  → end (prefix (domain-telescope T j) e) ≡ end (prefix T (St.domain-prefix-index j e))
domain-context-compose done ()
domain-context-compose (step A T) j = St.fin-cases
  (λ j → (e : Fin (suc (St.index j)))
    → end (prefix (domain-telescope (step A T) j) e)
      ≡ end (prefix (step A T) (St.domain-prefix-index j e))) j
  (λ e → St.fin-cases (λ e → end (prefix done e) ≡ _) e refl (λ ()))
  (λ q e → St.fin-cases
    (λ e → end (prefix (domain-telescope (step A T) (fsuc q)) e)
      ≡ end (prefix (step A T) (St.domain-prefix-index (fsuc q) e))) e
    refl (domain-context-compose T q))

prefix-zero-context : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs)
  → end (prefix T fzero) ≡ Γ
prefix-zero-context done = refl
prefix-zero-context (step A T) = refl

prefix-snoc-context : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs) (j : Fin n)
  → end (prefix T (fsuc j)) ≡ ext (end (domain-telescope T j)) (Catalogue.domain-type T j)
prefix-snoc-context done ()
prefix-snoc-context (step A T) j = St.fin-cases
  (λ j → end (prefix (step A T) (fsuc j))
    ≡ ext (end (domain-telescope (step A T) j)) (Catalogue.domain-type (step A T) j)) j
  (prefix-zero-context T) (prefix-snoc-context T)
