{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixMetadata where

-- Genuine source programs and ordinary application guards for every
-- domain position of every fixed head. Input tuples contain only its prior
-- arguments; no result code, bracket, or native typing premise is supplied.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import StrongCombinatory hiding (done; step)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryClassifiers as F
import CombinatoryCatalogueApplication as Apps
open import CombinatoryCatalogueSplit
open import CombinatoryCatalogueClosure using (cutType)
open import CombinatoryPrefixReannotation using (last-index)
open Catalogue using (Telescope; end; fold; fixed; tail; domain-telescope; domain-type; TupleSpine; runTuple; base-sub)

private variable Γ : Con

Domains : (h : B.Atom) (j : Fin (St.arity h)) → Telescope empty (St.domain-prefix-ranks (St.domain-ranks h) j)
Domains h j = domain-telescope (fixed h (F.canonical h)) j

arity : (h : B.Atom) → Fin (St.arity h) → Nat
arity h j = St.domain-rank (St.domain-ranks h) j

result-rank : (h : B.Atom) → Fin (St.arity h) → Nat
result-rank h j = St.suffix-rank (St.domain-ranks h) (St.tail-rank h) (fsuc j)

Domain : (h : B.Atom) (j : Fin (St.arity h)) → Ty (end (Domains h j)) (arity h j)
Domain h j = domain-type (fixed h (F.canonical h)) j

Result : (h : B.Atom) (j : Fin (St.arity h)) → Ty (ext (end (Domains h j)) (Domain h j)) (result-rank h j)
Result h j = after-domain-exact (fixed h (F.canonical h)) (tail h (F.canonical h)) j

domain-head : (h : B.Atom) → Fin (St.arity h) → Tm empty
domain-head h j = exposure (St.domain-prefix h j (last-index (St.index j))) (F.canonical h)

family-head : (h : B.Atom) → Fin (St.arity h) → Tm empty
family-head h j = exposure (St.full h (fsuc j)) (F.canonical h)

domain-head-typed : (h : B.Atom) (j : Fin (St.arity h))
  → tyOf (domain-head h j) ≡ (St.product-rank (St.domain-prefix-ranks (St.domain-ranks h) j) zero ,
      fold (Domains h j) (U (arity h j)))
domain-head-typed h j =
  cong (cutType (Domains h j) (last-index (St.index j)))
    (suffix-last (St.domain-prefix-ranks (St.domain-ranks h) j) (arity h j))
  ∙ cut-full (Domains h j) (arity h j)

family-head-typed : (h : B.Atom) (j : Fin (St.arity h))
  → tyOf (family-head h j)
    ≡ (St.product-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (suc (arity h j)) ,
      fold (Domains h j) (Pi (Domain h j) (U (result-rank h j))))
family-head-typed h j = cut-domain-split (fixed h (F.canonical h)) j (result-rank h j)

head-typed : (h : B.Atom) (j : Fin (St.arity h))
  → tyOf (Apps.basis-subject h (F.canonical h))
    ≡ (St.product-rank (St.domain-prefix-ranks (St.domain-ranks h) j)
        (max (suc (arity h j)) (result-rank h j)) ,
      fold (Domains h j) (Pi (Domain h j) (Result h j)))
head-typed h j = Apps.basis-sorted h (F.canonical h)
  ∙ sym (Catalogue.fixed-classifier h (F.canonical h))
  ∙ fold-domain-split-exact (fixed h (F.canonical h)) (tail h (F.canonical h)) j

-- Finite head exposure has at most six prior domains. Here the literal
-- full prefix reduces to that same source telescope, so the existing
-- guarded decoder specializes directly, with no new decoding equation.
DomainDecoded : {Γ : Con} (h : B.Atom) (j : Fin (St.arity h)) → Set
DomainDecoded {Γ} h j = (σ : Sub Γ (end (Domains h j)))
  (ds : TupleSpine (Domains h j) σ (subTm (domain-head h j) (eps {Γ = Γ})))
  (p : tyOf (runTuple (Domains h j) σ (subTm (domain-head h j) (eps {Γ = Γ})) ds)
    ≡ (zero , U (arity h j)))
  → El (arity h j) (runTuple (Domains h j) σ (subTm (domain-head h j) (eps {Γ = Γ})) ds) p
    ≡ subTy (Domain h j) σ

decode-domain : (h : B.Atom) (j : Fin (St.arity h)) → DomainDecoded {Γ} h j
decode-domain (B.K a b) j = St.fin-cases (λ q → DomainDecoded (B.K a b) (q)) j
    (λ σ ds p → decode-exposure-domain (B.K a b) (F.canonical (B.K a b))
      (fzero) (last-index 0) σ ds p)
    (λ q0 → St.fin-cases (λ q → DomainDecoded (B.K a b) (fsuc (q))) q0
        (λ σ ds p → decode-exposure-domain (B.K a b) (F.canonical (B.K a b))
          (fsuc (fzero)) (last-index 1) σ ds p)
        (λ q1 → St.fin-cases (λ q → DomainDecoded (B.K a b) (fsuc (fsuc (q)))) q1
            (λ σ ds p → decode-exposure-domain (B.K a b) (F.canonical (B.K a b))
              (fsuc (fsuc (fzero))) (last-index 2) σ ds p)
            (λ q2 → St.fin-cases (λ q → DomainDecoded (B.K a b) (fsuc (fsuc (fsuc (q))))) q2
                (λ σ ds p → decode-exposure-domain (B.K a b) (F.canonical (B.K a b))
                  (fsuc (fsuc (fsuc (fzero)))) (last-index 3) σ ds p)
                (λ ()))))
decode-domain (B.P a b) j = St.fin-cases (λ q → DomainDecoded (B.P a b) (q)) j
    (λ σ ds p → decode-exposure-domain (B.P a b) (F.canonical (B.P a b))
      (fzero) (last-index 0) σ ds p)
    (λ q0 → St.fin-cases (λ q → DomainDecoded (B.P a b) (fsuc (q))) q0
        (λ σ ds p → decode-exposure-domain (B.P a b) (F.canonical (B.P a b))
          (fsuc (fzero)) (last-index 1) σ ds p)
        (λ ()))
decode-domain (B.S a b c) j = St.fin-cases (λ q → DomainDecoded (B.S a b c) (q)) j
    (λ σ ds p → decode-exposure-domain (B.S a b c) (F.canonical (B.S a b c))
      (fzero) (last-index 0) σ ds p)
    (λ q0 → St.fin-cases (λ q → DomainDecoded (B.S a b c) (fsuc (q))) q0
        (λ σ ds p → decode-exposure-domain (B.S a b c) (F.canonical (B.S a b c))
          (fsuc (fzero)) (last-index 1) σ ds p)
        (λ q1 → St.fin-cases (λ q → DomainDecoded (B.S a b c) (fsuc (fsuc (q)))) q1
            (λ σ ds p → decode-exposure-domain (B.S a b c) (F.canonical (B.S a b c))
              (fsuc (fsuc (fzero))) (last-index 2) σ ds p)
            (λ q2 → St.fin-cases (λ q → DomainDecoded (B.S a b c) (fsuc (fsuc (fsuc (q))))) q2
                (λ σ ds p → decode-exposure-domain (B.S a b c) (F.canonical (B.S a b c))
                  (fsuc (fsuc (fsuc (fzero)))) (last-index 3) σ ds p)
                (λ q3 → St.fin-cases (λ q → DomainDecoded (B.S a b c) (fsuc (fsuc (fsuc (fsuc (q)))))) q3
                    (λ σ ds p → decode-exposure-domain (B.S a b c) (F.canonical (B.S a b c))
                      (fsuc (fsuc (fsuc (fsuc (fzero))))) (last-index 4) σ ds p)
                    (λ q4 → St.fin-cases (λ q → DomainDecoded (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) q4
                        (λ σ ds p → decode-exposure-domain (B.S a b c) (F.canonical (B.S a b c))
                          (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (last-index 5) σ ds p)
                        (λ ()))))))
decode-domain (B.I1 a) j = St.fin-cases (λ q → DomainDecoded (B.I1 a) (q)) j
    (λ σ ds p → decode-exposure-domain (B.I1 a) (F.canonical (B.I1 a))
      (fzero) (last-index 0) σ ds p)
    (λ q0 → St.fin-cases (λ q → DomainDecoded (B.I1 a) (fsuc (q))) q0
        (λ σ ds p → decode-exposure-domain (B.I1 a) (F.canonical (B.I1 a))
          (fsuc (fzero)) (last-index 1) σ ds p)
        (λ ()))
decode-domain (B.I6 a b) j = St.fin-cases (λ q → DomainDecoded (B.I6 a b) (q)) j
    (λ σ ds p → decode-exposure-domain (B.I6 a b) (F.canonical (B.I6 a b))
      (fzero) (last-index 0) σ ds p)
    (λ ())
decode-domain (B.I7 a b) j = St.fin-cases (λ q → DomainDecoded (B.I7 a b) (q)) j
    (λ σ ds p → decode-exposure-domain (B.I7 a b) (F.canonical (B.I7 a b))
      (fzero) (last-index 0) σ ds p)
    (λ q0 → St.fin-cases (λ q → DomainDecoded (B.I7 a b) (fsuc (q))) q0
        (λ σ ds p → decode-exposure-domain (B.I7 a b) (F.canonical (B.I7 a b))
          (fsuc (fzero)) (last-index 1) σ ds p)
        (λ ()))
decode-domain (B.P3 a b c) j = St.fin-cases (λ q → DomainDecoded (B.P3 a b c) (q)) j
    (λ σ ds p → decode-exposure-domain (B.P3 a b c) (F.canonical (B.P3 a b c))
      (fzero) (last-index 0) σ ds p)
    (λ ())

module Applied {Γ : Con} (h : B.Atom) (j : Fin (St.arity h)) (σ : Sub Γ (end (Domains h j))) where
  private
    reindex : ∀ {r} (A : Ty (end (Domains h j)) r) (f : Tm empty)
      → tyOf f ≡ (St.product-rank (St.domain-prefix-ranks (St.domain-ranks h) j) r , fold (Domains h j) A)
      → tyOf (subTm f (eps {Γ = Γ}))
        ≡ (St.product-rank (St.domain-prefix-ranks (St.domain-ranks h) j) r ,
          subTy (fold (Domains h j) A) (base-sub (Domains h j) σ))
    reindex {r} A f pf = cong (λ X → subRanked X (eps {Γ = Γ})) pf
      ∙ λ i → St.product-rank (St.domain-prefix-ranks (St.domain-ranks h) j) r ,
        subTy (fold (Domains h j) A) (sym (eta-empty (base-sub (Domains h j) σ)) i)

  domain-construction = Apps.construct (Domains h j) (U (arity h j)) σ (subTm (domain-head h j) (eps {Γ = Γ}))
    (reindex (U (arity h j)) (domain-head h j) (domain-head-typed h j))
  family-construction = Apps.construct (Domains h j) (Pi (Domain h j) (U (result-rank h j))) σ
    (subTm (family-head h j) (eps {Γ = Γ}))
    (reindex (Pi (Domain h j) (U (result-rank h j))) (family-head h j) (family-head-typed h j))
  head-construction = Apps.construct (Domains h j) (Pi (Domain h j) (Result h j)) σ
    (subTm (Apps.basis-subject h (F.canonical h)) (eps {Γ = Γ}))
    (reindex (Pi (Domain h j) (Result h j)) (Apps.basis-subject h (F.canonical h)) (head-typed h j))

  D : Tm Γ
  D = runTuple (Domains h j) σ (subTm (domain-head h j) (eps {Γ = Γ})) (fst domain-construction)
  E : Tm Γ
  E = runTuple (Domains h j) σ (subTm (family-head h j) (eps {Γ = Γ})) (fst family-construction)
  head : Tm Γ
  head = runTuple (Domains h j) σ (subTm (Apps.basis-subject h (F.canonical h)) (eps {Γ = Γ})) (fst head-construction)

  pD : tyOf D ≡ (zero , U (arity h j))
  pD = snd domain-construction ∙ λ i → zero , U-sub (arity h j) σ i

  pE-base : tyOf E ≡ (suc (arity h j) , Pi (subTy (Domain h j) σ) (U (result-rank h j)))
  pE-base = snd family-construction
    ∙ (λ i → suc (arity h j) , Pi-sub (Domain h j) (U (result-rank h j)) σ i)
    ∙ (λ i → suc (arity h j) , Pi (subTy (Domain h j) σ) (U-sub (result-rank h j) (lift σ (Domain h j)) i))

  pHead : tyOf head ≡ (max (suc (arity h j)) (result-rank h j) , subTy (Pi (Domain h j) (Result h j)) σ)
  pHead = snd head-construction

  domain-decoded : El (arity h j) D pD ≡ subTy (Domain h j) σ
  domain-decoded = decode-domain {Γ} h j σ (fst domain-construction) pD

  pE : tyOf E ≡ (suc (arity h j) , Pi (El (arity h j) D pD) (U (result-rank h j)))
  pE = pE-base ∙ λ i → suc (arity h j) , Pi (sym domain-decoded i) (U (result-rank h j))
