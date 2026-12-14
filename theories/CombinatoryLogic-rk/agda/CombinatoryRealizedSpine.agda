{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizedSpine where

-- A realized prefix retains its actual source application sequence and
-- residual type; it does not assert equality to a chosen guard proof.
open import PTSPrelude
open import FiniteSyntax using (fzero)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Maybe using (just)
open import Cubical.Data.Maybe.Properties using (just-inj)
import StrongCombinatory as C
import CatalogueStages as St
import AnnotatedCombinatorySource as A
import CombinatoryPrefixReannotation as P
import CombinatoryHeadTyping as H
import CombinatoryArgumentRealization as V
import CombinatoryTypedPackages as Q
open C.Catalogue using (Telescope; done; step; end; fold; prefix; remaining; TupleSpine; runTuple)

module _ {n : Nat} (Ω : A.CatalogueSource.Context n) where
  record Realization (h : P.Head) (xs : P.Arguments n) (package : Q.Package C.empty)
    (σ : C.Sub (A.CatalogueSource.world Ω) (Q.context package)) : Set where
    field
      sequence : TupleSpine (Q.telescope package) σ (C.subTm (H.subject h) C.eps)
      realized : A.CatalogueSource.Realizes Ω (P.annotated h xs)
        (runTuple (Q.telescope package) σ (C.subTm (H.subject h) C.eps) sequence)
      sorted : C.tyOf (runTuple (Q.telescope package) σ (C.subTm (H.subject h) C.eps) sequence)
        ≡ (Q.rank package , C.subTy (Q.tail package) σ)
  open Realization public

  At : P.Head → P.Arguments n → Q.Package C.empty → Set
  At h xs package = (σ : C.Sub (A.CatalogueSource.world Ω) (Q.context package))
    → V.Tuple Ω (Q.telescope package) σ xs → Realization h xs package σ

  move-at : {h : P.Head} {xs : P.Arguments n} {L R : Q.Package C.empty}
    → L ≡ R → At h xs L → At h xs R
  move-at {h} {xs} p = subst (At h xs) p

  assemble : (h : P.Head) (xs : P.Arguments n) (package : Q.Package C.empty)
    (σ : C.Sub (A.CatalogueSource.world Ω) (Q.context package))
    (t : C.Tm (A.CatalogueSource.world Ω))
    → A.CatalogueSource.Realizes Ω (P.annotated h xs) t
    → C.tyOf t ≡ (Q.rank package , C.subTy (Q.tail package) σ)
    → Σ (TupleSpine (Q.telescope package) σ (C.subTm (H.subject h) C.eps))
        (λ ds → runTuple (Q.telescope package) σ (C.subTm (H.subject h) C.eps) ds ≡ t)
    → Realization h xs package σ
  assemble h xs package σ t rt pt (ds , p) = record
    { sequence = ds
    ; realized = subst (A.CatalogueSource.Realizes Ω (P.annotated h xs)) (sym p) rt
    ; sorted = cong C.tyOf p ∙ pt
    }

zero-package : (c : P.Classifier) → Q.Package C.empty
zero-package c = Q.from done (fold (H.telescope c) (H.tail c))

private
  prefix-zero : ∀ {Γ n r} {rs : St.Ranks n} (T : Telescope Γ rs) (D : C.Ty (end T) r)
    → Q.from (prefix T fzero) (remaining T D fzero) ≡ Q.from done (fold T D)
  prefix-zero done D = refl
  prefix-zero (step A T) D = refl

zero-at : (c : P.Classifier) → Q.at c zero ≡ just (zero-package c)
zero-at c = cong just (prefix-zero (H.telescope c) (H.tail c))

empty-realized : ∀ {n} (Ω : A.CatalogueSource.Context n) (h : P.Head)
  → At Ω h P.empty (zero-package (P.classifier h))
empty-realized Ω h σ args = record
  { sequence = tt
  ; realized = A.CatalogueSource.atom-code (P.label h)
  ; sorted = cong (λ X → C.subRanked X (C.eps {Γ = A.CatalogueSource.world Ω})) (H.head-typed h)
      ∙ λ i → St.product-rank (P.ranks (P.classifier h)) (P.tail-rank (P.classifier h)) ,
          C.subTy (fold (H.telescope (P.classifier h)) (H.tail (P.classifier h)))
            (sym (C.eta-empty σ) i)
  }

empty-at : ∀ {n} (Ω : A.CatalogueSource.Context n) (h : P.Head) (package : Q.Package C.empty)
  → Q.at (P.classifier h) zero ≡ just package → At Ω h P.empty package
empty-at Ω h package p = move-at Ω
  (just-inj _ _ (sym (zero-at (P.classifier h)) ∙ p)) (empty-realized Ω h)
