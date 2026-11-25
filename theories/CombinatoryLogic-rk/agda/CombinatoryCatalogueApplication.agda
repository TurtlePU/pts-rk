{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCatalogueApplication where

-- Every fixed scheme can be applied to an actual source tuple using only
-- the ordinary function and argument types. This constructs all Ap guards.
open import PTSPrelude
open import Cubical.Data.Unit.Base using (tt)
open import FiniteSyntax using (Fin)
open import StrongCombinatory hiding (done; step)
open import CombinatoryLogical using (instantiateAp; instantiate-type)
import CatalogueBasis as Basis
import CatalogueStages as St
open Catalogue using (Telescope; done; step; end; fold; prefix; base-sub; TupleSpine; runTuple)

private
  variable Γ Δ : Con

construct : ∀ {n r} {rs : St.Ranks n} (T : Telescope Δ rs)
  (D : Ty (end T) r) (σ : Sub Γ (end T)) (f : Tm Γ)
  → tyOf f ≡ (St.product-rank rs r , subTy (fold T D) (base-sub T σ))
  → Σ (TupleSpine T σ f) (λ ds → tyOf (runTuple T σ f ds) ≡ (r , subTy D σ))
construct done D σ f pf = tt , pf
construct {r = r} (step {rs = rs} A T) D σ f pf =
  (d , fst more) , snd more
  where
  η = base-sub T σ
  d : Ap f (sndS η)
  d = instantiateAp (fstS η) A (fold T D) f (sndS η) pf (sndType η)
  pd : tyOf (runAp d) ≡ (St.product-rank rs r , subTy (fold T D) η)
  pd = instantiate-type (fstS η) A (fold T D) f (sndS η) pf (sndType η)
    ∙ λ i → St.product-rank rs r , subTy (fold T D) (eta-pair η i)
  more = construct T D σ (runAp d) pd

full-arguments : (h : Basis.Atom) (g : ClassifierGuard h)
  (e : Fin (suc (St.arity h))) (σ : FullTuple h g e Γ) → FullArgs h g e σ
full-arguments h g e σ = fst (construct T (U r) σ f pf)
  where
  T = prefix (Catalogue.fixed h g) e
  r = St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e
  f = subTm (exposure (St.full h e) g) eps
  pf : tyOf f ≡ (St.prefix-rank (St.domain-ranks h) e , subTy (fold T (U r)) (base-sub T σ))
  pf = λ i → St.prefix-rank (St.domain-ranks h) e ,
    subTy (fold T (U r)) (sym (eta-empty (base-sub T σ)) i)

full-result : (h : Basis.Atom) (g : ClassifierGuard h)
  (e : Fin (suc (St.arity h))) (σ : FullTuple h g e Γ)
  → tyOf (fullRun h g e σ (full-arguments h g e σ))
    ≡ (zero , U (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e))
full-result h g e σ = snd (construct T (U r) σ f pf) ∙ λ i → zero , U-sub r σ i
  where
  T = prefix (Catalogue.fixed h g) e
  r = St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e
  f = subTm (exposure (St.full h e) g) eps
  pf : tyOf f ≡ (St.prefix-rank (St.domain-ranks h) e , subTy (fold T (U r)) (base-sub T σ))
  pf = λ i → St.prefix-rank (St.domain-ranks h) e ,
    subTy (fold T (U r)) (sym (eta-empty (base-sub T σ)) i)

full-decoded : (h : Basis.Atom) (g : ClassifierGuard h)
  (e : Fin (suc (St.arity h))) (σ : FullTuple h g e Γ)
  → El (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e)
      (fullRun h g e σ (full-arguments h g e σ)) (full-result h g e σ)
    ≡ subTy (Catalogue.remaining (Catalogue.fixed h g) (Catalogue.tail h g) e) σ
full-decoded h g e σ = decode-exposure-full h g e σ
  (full-arguments h g e σ) (full-result h g e σ)

sort-arguments : (h : Basis.Atom) (g : ClassifierGuard h)
  (k : Fin (suc (St.arity h))) (e : Fin (suc (St.index k))) (d : Nat)
  (σ : SortTuple h g k e Γ) → SortArgs h g k e d σ
sort-arguments h g k e d σ = fst (construct T (U r) σ f pf)
  where
  T = prefix (prefix (Catalogue.fixed h g) k) e
  r = St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e
  f = subTm (exposure (St.sort-tail h k e d) g) eps
  pf : tyOf f ≡ (St.prefix-rank (St.take-ranks (St.domain-ranks h) k) e ,
    subTy (fold T (U r)) (base-sub T σ))
  pf = λ i → St.prefix-rank (St.take-ranks (St.domain-ranks h) k) e ,
    subTy (fold T (U r)) (sym (eta-empty (base-sub T σ)) i)

sort-result : (h : Basis.Atom) (g : ClassifierGuard h)
  (k : Fin (suc (St.arity h))) (e : Fin (suc (St.index k))) (d : Nat)
  (σ : SortTuple h g k e Γ)
  → tyOf (sortRun h g k e d σ (sort-arguments h g k e d σ))
    ≡ (zero , U (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e))
sort-result h g k e d σ = snd (construct T (U r) σ f pf) ∙ λ i → zero , U-sub r σ i
  where
  T = prefix (prefix (Catalogue.fixed h g) k) e
  r = St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e
  f = subTm (exposure (St.sort-tail h k e d) g) eps
  pf : tyOf f ≡ (St.prefix-rank (St.take-ranks (St.domain-ranks h) k) e ,
    subTy (fold T (U r)) (base-sub T σ))
  pf = λ i → St.prefix-rank (St.take-ranks (St.domain-ranks h) k) e ,
    subTy (fold T (U r)) (sym (eta-empty (base-sub T σ)) i)

sort-decoded : (h : Basis.Atom) (g : ClassifierGuard h)
  (k : Fin (suc (St.arity h))) (e : Fin (suc (St.index k))) (d : Nat)
  (σ : SortTuple h g k e Γ)
  → El (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e)
      (sortRun h g k e d σ (sort-arguments h g k e d σ)) (sort-result h g k e d σ)
    ≡ subTy (Catalogue.remaining (prefix (Catalogue.fixed h g) k) (U d) e) σ
sort-decoded h g k e d σ = decode-exposure-sort h g k e d σ
  (sort-arguments h g k e d σ) (sort-result h g k e d σ)

domain-arguments : (h : Basis.Atom) (g : ClassifierGuard h)
  (j : Fin (St.arity h)) (e : Fin (suc (St.index j)))
  (σ : DomainTuple h g j e Γ) → DomainArgs h g j e σ
domain-arguments h g j e σ = fst (construct T (U r) σ f pf)
  where
  T = prefix (Catalogue.domain-telescope (Catalogue.fixed h g) j) e
  r = St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j)
    (St.domain-rank (St.domain-ranks h) j) e
  f = subTm (exposure (St.domain-prefix h j e) g) eps
  pf : tyOf f ≡ (St.prefix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) e ,
    subTy (fold T (U r)) (base-sub T σ))
  pf = λ i → St.prefix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) e ,
    subTy (fold T (U r)) (sym (eta-empty (base-sub T σ)) i)

domain-result : (h : Basis.Atom) (g : ClassifierGuard h)
  (j : Fin (St.arity h)) (e : Fin (suc (St.index j))) (σ : DomainTuple h g j e Γ)
  → tyOf (domainRun h g j e σ (domain-arguments h g j e σ))
    ≡ (zero , U (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j)
      (St.domain-rank (St.domain-ranks h) j) e))
domain-result h g j e σ = snd (construct T (U r) σ f pf) ∙ λ i → zero , U-sub r σ i
  where
  T = prefix (Catalogue.domain-telescope (Catalogue.fixed h g) j) e
  r = St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j)
    (St.domain-rank (St.domain-ranks h) j) e
  f = subTm (exposure (St.domain-prefix h j e) g) eps
  pf : tyOf f ≡ (St.prefix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) e ,
    subTy (fold T (U r)) (base-sub T σ))
  pf = λ i → St.prefix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) e ,
    subTy (fold T (U r)) (sym (eta-empty (base-sub T σ)) i)

domain-decoded : (h : Basis.Atom) (g : ClassifierGuard h)
  (j : Fin (St.arity h)) (e : Fin (suc (St.index j))) (σ : DomainTuple h g j e Γ)
  → El (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j)
      (St.domain-rank (St.domain-ranks h) j) e)
      (domainRun h g j e σ (domain-arguments h g j e σ)) (domain-result h g j e σ)
    ≡ subTy (Catalogue.remaining (Catalogue.domain-telescope (Catalogue.fixed h g) j)
      (Catalogue.domain-type (Catalogue.fixed h g) j) e) σ
domain-decoded h g j e σ = decode-exposure-domain h g j e σ
  (domain-arguments h g j e σ) (domain-result h g j e σ)

-- Splitting a telescope is an equality of ranked source types, including
-- the rank arithmetic, so partial application never needs a guessed type.
fold-split : ∀ {n r} {rs : St.Ranks n} (T : Telescope Δ rs)
  (D : Ty (end T) r) (e : Fin (suc n)) → PathP (λ _ → RankedTy Δ)
    (St.product-rank rs r , fold T D)
    (St.product-rank (St.take-ranks rs e) (St.suffix-rank rs r e) ,
      fold (prefix T e) (Catalogue.remaining T D e))
fold-split {r = r} done D e = St.fin-cases
  (λ e → PathP (λ _ → RankedTy _)
    (r , D) (St.product-rank (St.take-ranks St.[] e) (St.suffix-rank St.[] r e) ,
      fold (prefix done e) (Catalogue.remaining done D e))) e refl (λ ())
fold-split {r = r} {rs = a St.∷ rs} (step A T) D e = St.fin-cases
  (λ e → PathP (λ _ → RankedTy _)
    (St.product-rank (a St.∷ rs) r , fold (step A T) D)
    (St.product-rank (St.take-ranks (a St.∷ rs) e) (St.suffix-rank (a St.∷ rs) r e) ,
      fold (prefix (step A T) e) (Catalogue.remaining (step A T) D e))) e refl
  (λ q → cong (λ X → max (suc a) (fst X) , Pi A (snd X)) (fold-split T D q))

apply-prefix : ∀ {n r} {rs : St.Ranks n} (T : Telescope empty rs)
  (D : Ty (end T) r) (e : Fin (suc n)) (σ : Sub Γ (end (prefix T e)))
  (f : Tm empty) → tyOf f ≡ (St.product-rank rs r , fold T D)
  → Σ (TupleSpine (prefix T e) σ (subTm f eps))
      (λ ds → tyOf (runTuple (prefix T e) σ (subTm f eps) ds)
        ≡ (St.suffix-rank rs r e , subTy (Catalogue.remaining T D e) σ))
apply-prefix {Γ = Γ} {r = r} {rs = rs} T D e σ f pf =
  construct (prefix T e) (Catalogue.remaining T D e) σ (subTm f eps)
    (cong (λ X → subRanked X (eps {Γ = Γ})) (pf ∙ fold-split T D e)
      ∙ λ i → St.product-rank (St.take-ranks rs e) (St.suffix-rank rs r e) ,
        subTy (fold (prefix T e) (Catalogue.remaining T D e))
          (sym (eta-empty (base-sub (prefix T e) σ)) i))

basis-subject : (h : Basis.Atom) → ClassifierGuard h → Tm empty
basis-subject (Basis.K a b) g = K-atom a b
basis-subject (Basis.P a b) g = P a b
basis-subject (Basis.S a b c) g = S-guarded a b c g
basis-subject (Basis.I1 a) g = I1 a
basis-subject (Basis.I6 a b) g = I6 a b
basis-subject (Basis.I7 a b) g = I7 a b
basis-subject (Basis.P3 a b c) g = P3 a b c

basis-sorted : (h : Basis.Atom) (g : ClassifierGuard h)
  → tyOf (basis-subject h g) ≡ (Basis.rank h , classifierType h g)
basis-sorted (Basis.K a b) g = refl
basis-sorted (Basis.P a b) g = refl
basis-sorted (Basis.S a b c) g = refl
basis-sorted (Basis.I1 a) g = refl
basis-sorted (Basis.I6 a b) g = refl
basis-sorted (Basis.I7 a b) g = refl
basis-sorted (Basis.P3 a b c) g = refl

-- In particular, this constructs the exact K(3), S(5) and I1(1) prefix
-- applications used by bracket abstraction, without a final inhabitant.
basis-prefix : (h : Basis.Atom) (g : ClassifierGuard h)
  (e : Fin (suc (St.arity h))) (σ : FullTuple h g e Γ)
  → Σ (TupleSpine (prefix (Catalogue.fixed h g) e) σ (subTm (basis-subject h g) eps))
      (λ ds → tyOf (runTuple (prefix (Catalogue.fixed h g) e) σ
        (subTm (basis-subject h g) eps) ds)
        ≡ (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e ,
          subTy (Catalogue.remaining (Catalogue.fixed h g) (Catalogue.tail h g) e) σ))
basis-prefix h g e σ = apply-prefix (Catalogue.fixed h g) (Catalogue.tail h g) e σ
  (basis-subject h g) (basis-sorted h g ∙ sym (Catalogue.fixed-classifier h g))
