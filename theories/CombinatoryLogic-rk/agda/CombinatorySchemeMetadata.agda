{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySchemeMetadata where

-- Source metadata for every prefix-sort classifier, hence for every fixed
-- stage head used recursively by output reannotation. The head's ordinary
-- literal classifier is input; all metadata programs are fixed catalogue
-- stages and all their application guards are constructed below.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import StrongCombinatory hiding (done; step)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryClassifiers as F
import CombinatoryCatalogueApplication as Apps
import CombinatoryPrefixMetadata as Original
open import CombinatoryCatalogueSplit
open import CombinatoryPrefixReannotation using (last-index; below-index)
open Catalogue using (Telescope; end; fold; fixed; prefix; domain-telescope; domain-type; TupleSpine; runTuple; base-sub)
private variable Γ : Con

TelescopeOf : (h : B.Atom) (k : Fin (suc (St.arity h))) → Telescope empty (St.take-ranks (St.domain-ranks h) k)
TelescopeOf h k = prefix (fixed h (F.canonical h)) k

Domains : (h : B.Atom) (k : Fin (suc (St.arity h))) (j : Fin (St.index k))
  → Telescope empty (St.domain-prefix-ranks (St.take-ranks (St.domain-ranks h) k) j)
Domains h k j = domain-telescope (TelescopeOf h k) j

arity : (h : B.Atom) (k : Fin (suc (St.arity h))) → Fin (St.index k) → Nat
arity h k j = St.domain-rank (St.take-ranks (St.domain-ranks h) k) j

result-rank : (h : B.Atom) (k : Fin (suc (St.arity h))) → Fin (St.index k) → Nat
result-rank h k j = St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero (fsuc j)

Domain : (h : B.Atom) (k : Fin (suc (St.arity h))) (j : Fin (St.index k))
  → Ty (end (Domains h k j)) (arity h k j)
Domain h k j = domain-type (TelescopeOf h k) j

Result : (h : B.Atom) (k : Fin (suc (St.arity h))) (d : Nat) (j : Fin (St.index k))
  → Ty (ext (end (Domains h k j)) (Domain h k j)) (result-rank h k j)
Result h k d j = after-domain-exact (TelescopeOf h k) (U d) j

domain-head : (h : B.Atom) (k : Fin (suc (St.arity h))) → Fin (St.index k) → Tm empty
domain-head h k j = exposure
  (St.domain-prefix h (below-index k j) (last-index (St.index (below-index k j)))) (F.canonical h)

family-head : (h : B.Atom) (k : Fin (suc (St.arity h))) (d : Nat) → Fin (St.index k) → Tm empty
family-head h k d j = exposure (St.sort-tail h k (fsuc j) d) (F.canonical h)

DomainHeadTyped : (h : B.Atom) (k : Fin (suc (St.arity h))) → Fin (St.index k) → Set
DomainHeadTyped h k j = tyOf (domain-head h k j)
  ≡ (St.product-rank (St.domain-prefix-ranks (St.take-ranks (St.domain-ranks h) k) j) zero ,
    fold (Domains h k j) (U (arity h k j)))

domain-head-typed : (h : B.Atom) (k : Fin (suc (St.arity h))) (j : Fin (St.index k)) → DomainHeadTyped h k j
domain-head-typed (B.K a b) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainHeadTyped (B.K a b) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainHeadTyped (B.K a b) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fzero)) (q)) j
            (Original.domain-head-typed (B.K a b) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainHeadTyped (B.K a b) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fsuc (fzero))) (q)) j
                (Original.domain-head-typed (B.K a b) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.domain-head-typed (B.K a b) (fsuc (fzero)))
                    (λ ())))
            (λ q2 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (q)))))) → DomainHeadTyped (B.K a b) (fsuc (fsuc (fsuc (q)))) j) q2
                (λ j → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (q)) j
                    (Original.domain-head-typed (B.K a b) (fzero))
                    (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (q))) z0
                        (Original.domain-head-typed (B.K a b) (fsuc (fzero)))
                        (λ z1 → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (q)))) z1
                            (Original.domain-head-typed (B.K a b) (fsuc (fsuc (fzero))))
                            (λ ()))))
                (λ q3 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (q))))))) → DomainHeadTyped (B.K a b) (fsuc (fsuc (fsuc (fsuc (q))))) j) q3
                    (λ j → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (q)) j
                        (Original.domain-head-typed (B.K a b) (fzero))
                        (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (q))) z0
                            (Original.domain-head-typed (B.K a b) (fsuc (fzero)))
                            (λ z1 → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (q)))) z1
                                (Original.domain-head-typed (B.K a b) (fsuc (fsuc (fzero))))
                                (λ z2 → St.fin-cases (λ q → DomainHeadTyped (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (q))))) z2
                                    (Original.domain-head-typed (B.K a b) (fsuc (fsuc (fsuc (fzero)))))
                                    (λ ())))))
                    (λ ())))))
domain-head-typed (B.P a b) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainHeadTyped (B.P a b) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainHeadTyped (B.P a b) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainHeadTyped (B.P a b) (fsuc (fzero)) (q)) j
            (Original.domain-head-typed (B.P a b) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainHeadTyped (B.P a b) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainHeadTyped (B.P a b) (fsuc (fsuc (fzero))) (q)) j
                (Original.domain-head-typed (B.P a b) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.P a b) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.domain-head-typed (B.P a b) (fsuc (fzero)))
                    (λ ())))
            (λ ())))
domain-head-typed (B.S a b c) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainHeadTyped (B.S a b c) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainHeadTyped (B.S a b c) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fzero)) (q)) j
            (Original.domain-head-typed (B.S a b c) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainHeadTyped (B.S a b c) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fzero))) (q)) j
                (Original.domain-head-typed (B.S a b c) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.domain-head-typed (B.S a b c) (fsuc (fzero)))
                    (λ ())))
            (λ q2 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (q)))))) → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (q)))) j) q2
                (λ j → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (q)) j
                    (Original.domain-head-typed (B.S a b c) (fzero))
                    (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (q))) z0
                        (Original.domain-head-typed (B.S a b c) (fsuc (fzero)))
                        (λ z1 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (q)))) z1
                            (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fzero))))
                            (λ ()))))
                (λ q3 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (q))))))) → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (q))))) j) q3
                    (λ j → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (q)) j
                        (Original.domain-head-typed (B.S a b c) (fzero))
                        (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (q))) z0
                            (Original.domain-head-typed (B.S a b c) (fsuc (fzero)))
                            (λ z1 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (q)))) z1
                                (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fzero))))
                                (λ z2 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (q))))) z2
                                    (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fsuc (fzero)))))
                                    (λ ())))))
                    (λ q4 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (fsuc (q)))))))) → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (q)))))) j) q4
                        (λ j → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (q)) j
                            (Original.domain-head-typed (B.S a b c) (fzero))
                            (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (q))) z0
                                (Original.domain-head-typed (B.S a b c) (fsuc (fzero)))
                                (λ z1 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (q)))) z1
                                    (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fzero))))
                                    (λ z2 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (q))))) z2
                                        (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fsuc (fzero)))))
                                        (λ z3 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (q)))))) z3
                                            (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))))
                                            (λ ()))))))
                        (λ q5 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))))) → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) j) q5
                            (λ j → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (q)) j
                                (Original.domain-head-typed (B.S a b c) (fzero))
                                (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (q))) z0
                                    (Original.domain-head-typed (B.S a b c) (fsuc (fzero)))
                                    (λ z1 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (q)))) z1
                                        (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fzero))))
                                        (λ z2 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (q))))) z2
                                            (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fsuc (fzero)))))
                                            (λ z3 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (q)))))) z3
                                                (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))))
                                                (λ z4 → St.fin-cases (λ q → DomainHeadTyped (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) z4
                                                    (Original.domain-head-typed (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))
                                                    (λ ())))))))
                            (λ ())))))))
domain-head-typed (B.I1 a) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainHeadTyped (B.I1 a) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainHeadTyped (B.I1 a) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainHeadTyped (B.I1 a) (fsuc (fzero)) (q)) j
            (Original.domain-head-typed (B.I1 a) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainHeadTyped (B.I1 a) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainHeadTyped (B.I1 a) (fsuc (fsuc (fzero))) (q)) j
                (Original.domain-head-typed (B.I1 a) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.domain-head-typed (B.I1 a) (fsuc (fzero)))
                    (λ ())))
            (λ ())))
domain-head-typed (B.I6 a b) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainHeadTyped (B.I6 a b) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainHeadTyped (B.I6 a b) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainHeadTyped (B.I6 a b) (fsuc (fzero)) (q)) j
            (Original.domain-head-typed (B.I6 a b) (fzero))
            (λ ()))
        (λ ()))
domain-head-typed (B.I7 a b) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainHeadTyped (B.I7 a b) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainHeadTyped (B.I7 a b) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainHeadTyped (B.I7 a b) (fsuc (fzero)) (q)) j
            (Original.domain-head-typed (B.I7 a b) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainHeadTyped (B.I7 a b) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainHeadTyped (B.I7 a b) (fsuc (fsuc (fzero))) (q)) j
                (Original.domain-head-typed (B.I7 a b) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainHeadTyped (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.domain-head-typed (B.I7 a b) (fsuc (fzero)))
                    (λ ())))
            (λ ())))
domain-head-typed (B.P3 a b c) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainHeadTyped (B.P3 a b c) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainHeadTyped (B.P3 a b c) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainHeadTyped (B.P3 a b c) (fsuc (fzero)) (q)) j
            (Original.domain-head-typed (B.P3 a b c) (fzero))
            (λ ()))
        (λ ()))

family-head-typed : (h : B.Atom) (k : Fin (suc (St.arity h))) (d : Nat) (j : Fin (St.index k))
  → tyOf (family-head h k d j)
    ≡ (St.product-rank (St.domain-prefix-ranks (St.take-ranks (St.domain-ranks h) k) j) (suc (arity h k j)) ,
      fold (Domains h k j) (Pi (Domain h k j) (U (result-rank h k j))))
family-head-typed h k d j = cut-domain-split (TelescopeOf h k) j (result-rank h k j)

DomainDecoded : {Γ : Con} (h : B.Atom) (k : Fin (suc (St.arity h))) (j : Fin (St.index k)) → Set
DomainDecoded {Γ} h k j = (σ : Sub Γ (end (Domains h k j)))
  (ds : TupleSpine (Domains h k j) σ (subTm (domain-head h k j) (eps {Γ = Γ})))
  (p : tyOf (runTuple (Domains h k j) σ (subTm (domain-head h k j) (eps {Γ = Γ})) ds)
    ≡ (zero , U (arity h k j)))
  → El (arity h k j) (runTuple (Domains h k j) σ (subTm (domain-head h k j) (eps {Γ = Γ})) ds) p
    ≡ subTy (Domain h k j) σ

decode-domain : (h : B.Atom) (k : Fin (suc (St.arity h))) (j : Fin (St.index k)) → DomainDecoded {Γ} h k j
decode-domain {Γ} (B.K a b) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainDecoded {Γ} (B.K a b) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainDecoded {Γ} (B.K a b) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fzero)) (q)) j
            (Original.decode-domain {Γ} (B.K a b) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fzero))) (q)) j
                (Original.decode-domain {Γ} (B.K a b) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.decode-domain {Γ} (B.K a b) (fsuc (fzero)))
                    (λ ())))
            (λ q2 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (q)))))) → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fsuc (q)))) j) q2
                (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (q)) j
                    (Original.decode-domain {Γ} (B.K a b) (fzero))
                    (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (q))) z0
                        (Original.decode-domain {Γ} (B.K a b) (fsuc (fzero)))
                        (λ z1 → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (q)))) z1
                            (Original.decode-domain {Γ} (B.K a b) (fsuc (fsuc (fzero))))
                            (λ ()))))
                (λ q3 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (q))))))) → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fsuc (fsuc (q))))) j) q3
                    (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (q)) j
                        (Original.decode-domain {Γ} (B.K a b) (fzero))
                        (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (q))) z0
                            (Original.decode-domain {Γ} (B.K a b) (fsuc (fzero)))
                            (λ z1 → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (q)))) z1
                                (Original.decode-domain {Γ} (B.K a b) (fsuc (fsuc (fzero))))
                                (λ z2 → St.fin-cases (λ q → DomainDecoded {Γ} (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (q))))) z2
                                    (Original.decode-domain {Γ} (B.K a b) (fsuc (fsuc (fsuc (fzero)))))
                                    (λ ())))))
                    (λ ())))))
decode-domain {Γ} (B.P a b) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainDecoded {Γ} (B.P a b) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainDecoded {Γ} (B.P a b) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.P a b) (fsuc (fzero)) (q)) j
            (Original.decode-domain {Γ} (B.P a b) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainDecoded {Γ} (B.P a b) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.P a b) (fsuc (fsuc (fzero))) (q)) j
                (Original.decode-domain {Γ} (B.P a b) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.P a b) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.decode-domain {Γ} (B.P a b) (fsuc (fzero)))
                    (λ ())))
            (λ ())))
decode-domain {Γ} (B.S a b c) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainDecoded {Γ} (B.S a b c) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainDecoded {Γ} (B.S a b c) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fzero)) (q)) j
            (Original.decode-domain {Γ} (B.S a b c) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fzero))) (q)) j
                (Original.decode-domain {Γ} (B.S a b c) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.decode-domain {Γ} (B.S a b c) (fsuc (fzero)))
                    (λ ())))
            (λ q2 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (q)))))) → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (q)))) j) q2
                (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (q)) j
                    (Original.decode-domain {Γ} (B.S a b c) (fzero))
                    (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (q))) z0
                        (Original.decode-domain {Γ} (B.S a b c) (fsuc (fzero)))
                        (λ z1 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (q)))) z1
                            (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fzero))))
                            (λ ()))))
                (λ q3 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (q))))))) → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (q))))) j) q3
                    (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (q)) j
                        (Original.decode-domain {Γ} (B.S a b c) (fzero))
                        (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (q))) z0
                            (Original.decode-domain {Γ} (B.S a b c) (fsuc (fzero)))
                            (λ z1 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (q)))) z1
                                (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fzero))))
                                (λ z2 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (q))))) z2
                                    (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fzero)))))
                                    (λ ())))))
                    (λ q4 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (fsuc (q)))))))) → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (q)))))) j) q4
                        (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (q)) j
                            (Original.decode-domain {Γ} (B.S a b c) (fzero))
                            (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (q))) z0
                                (Original.decode-domain {Γ} (B.S a b c) (fsuc (fzero)))
                                (λ z1 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (q)))) z1
                                    (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fzero))))
                                    (λ z2 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (q))))) z2
                                        (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fzero)))))
                                        (λ z3 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (q)))))) z3
                                            (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))))
                                            (λ ()))))))
                        (λ q5 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))))) → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) j) q5
                            (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (q)) j
                                (Original.decode-domain {Γ} (B.S a b c) (fzero))
                                (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (q))) z0
                                    (Original.decode-domain {Γ} (B.S a b c) (fsuc (fzero)))
                                    (λ z1 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (q)))) z1
                                        (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fzero))))
                                        (λ z2 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (q))))) z2
                                            (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fzero)))))
                                            (λ z3 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (q)))))) z3
                                                (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))))
                                                (λ z4 → St.fin-cases (λ q → DomainDecoded {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) z4
                                                    (Original.decode-domain {Γ} (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))
                                                    (λ ())))))))
                            (λ ())))))))
decode-domain {Γ} (B.I1 a) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainDecoded {Γ} (B.I1 a) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainDecoded {Γ} (B.I1 a) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.I1 a) (fsuc (fzero)) (q)) j
            (Original.decode-domain {Γ} (B.I1 a) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainDecoded {Γ} (B.I1 a) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.I1 a) (fsuc (fsuc (fzero))) (q)) j
                (Original.decode-domain {Γ} (B.I1 a) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.decode-domain {Γ} (B.I1 a) (fsuc (fzero)))
                    (λ ())))
            (λ ())))
decode-domain {Γ} (B.I6 a b) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainDecoded {Γ} (B.I6 a b) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainDecoded {Γ} (B.I6 a b) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.I6 a b) (fsuc (fzero)) (q)) j
            (Original.decode-domain {Γ} (B.I6 a b) (fzero))
            (λ ()))
        (λ ()))
decode-domain {Γ} (B.I7 a b) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainDecoded {Γ} (B.I7 a b) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainDecoded {Γ} (B.I7 a b) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.I7 a b) (fsuc (fzero)) (q)) j
            (Original.decode-domain {Γ} (B.I7 a b) (fzero))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → DomainDecoded {Γ} (B.I7 a b) (fsuc (fsuc (q))) j) q1
            (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.I7 a b) (fsuc (fsuc (fzero))) (q)) j
                (Original.decode-domain {Γ} (B.I7 a b) (fzero))
                (λ z0 → St.fin-cases (λ q → DomainDecoded {Γ} (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (q))) z0
                    (Original.decode-domain {Γ} (B.I7 a b) (fsuc (fzero)))
                    (λ ())))
            (λ ())))
decode-domain {Γ} (B.P3 a b c) k = St.fin-cases (λ q → (j : Fin (St.index (q))) → DomainDecoded {Γ} (B.P3 a b c) (q) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → DomainDecoded {Γ} (B.P3 a b c) (fsuc (q)) j) q0
        (λ j → St.fin-cases (λ q → DomainDecoded {Γ} (B.P3 a b c) (fsuc (fzero)) (q)) j
            (Original.decode-domain {Γ} (B.P3 a b c) (fzero))
            (λ ()))
        (λ ()))

module Applied {Γ : Con} (h : B.Atom) (k : Fin (suc (St.arity h))) (d : Nat)
  (j : Fin (St.index k)) (f : Tm empty)
  (pf : tyOf f ≡ (St.product-rank (St.take-ranks (St.domain-ranks h) k) zero , fold (TelescopeOf h k) (U d)))
  (σ : Sub Γ (end (Domains h k j))) where
  private
    reindex : ∀ {r} (A : Ty (end (Domains h k j)) r) (g : Tm empty)
      → tyOf g ≡ (St.product-rank (St.domain-prefix-ranks (St.take-ranks (St.domain-ranks h) k) j) r , fold (Domains h k j) A)
      → tyOf (subTm g (eps {Γ = Γ}))
        ≡ (St.product-rank (St.domain-prefix-ranks (St.take-ranks (St.domain-ranks h) k) j) r ,
          subTy (fold (Domains h k j) A) (base-sub (Domains h k j) σ))
    reindex {r} A g pg = cong (λ X → subRanked X (eps {Γ = Γ})) pg
      ∙ λ i → St.product-rank (St.domain-prefix-ranks (St.take-ranks (St.domain-ranks h) k) j) r ,
        subTy (fold (Domains h k j) A) (sym (eta-empty (base-sub (Domains h k j) σ)) i)
    head-typed = pf ∙ fold-domain-split-exact (TelescopeOf h k) (U d) j

  domain-construction = Apps.construct (Domains h k j) (U (arity h k j)) σ (subTm (domain-head h k j) (eps {Γ = Γ}))
    (reindex (U (arity h k j)) (domain-head h k j) (domain-head-typed h k j))
  family-construction = Apps.construct (Domains h k j) (Pi (Domain h k j) (U (result-rank h k j))) σ
    (subTm (family-head h k d j) (eps {Γ = Γ}))
    (reindex (Pi (Domain h k j) (U (result-rank h k j))) (family-head h k d j) (family-head-typed h k d j))
  head-construction = Apps.construct (Domains h k j) (Pi (Domain h k j) (Result h k d j)) σ
    (subTm f (eps {Γ = Γ}))
    (reindex (Pi (Domain h k j) (Result h k d j)) f head-typed)

  D : Tm Γ
  D = runTuple (Domains h k j) σ (subTm (domain-head h k j) (eps {Γ = Γ})) (fst domain-construction)
  E : Tm Γ
  E = runTuple (Domains h k j) σ (subTm (family-head h k d j) (eps {Γ = Γ})) (fst family-construction)
  head : Tm Γ
  head = runTuple (Domains h k j) σ (subTm f (eps {Γ = Γ})) (fst head-construction)

  pD : tyOf D ≡ (zero , U (arity h k j))
  pD = snd domain-construction ∙ λ i → zero , U-sub (arity h k j) σ i

  pE-base : tyOf E ≡ (suc (arity h k j) , Pi (subTy (Domain h k j) σ) (U (result-rank h k j)))
  pE-base = snd family-construction
    ∙ (λ i → suc (arity h k j) , Pi-sub (Domain h k j) (U (result-rank h k j)) σ i)
    ∙ (λ i → suc (arity h k j) , Pi (subTy (Domain h k j) σ) (U-sub (result-rank h k j) (lift σ (Domain h k j)) i))

  pHead : tyOf head ≡ (max (suc (arity h k j)) (result-rank h k j) , subTy (Pi (Domain h k j) (Result h k d j)) σ)
  pHead = snd head-construction

  domain-decoded : El (arity h k j) D pD ≡ subTy (Domain h k j) σ
  domain-decoded = decode-domain {Γ} h k j σ (fst domain-construction) pD

  pE : tyOf E ≡ (suc (arity h k j) , Pi (El (arity h k j) D pD) (U (result-rank h k j)))
  pE = pE-base ∙ λ i → suc (arity h k j) , Pi (sym domain-decoded i) (U (result-rank h k j))
