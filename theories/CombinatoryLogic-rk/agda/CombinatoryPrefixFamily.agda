{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixFamily where

-- Uniform family decoding for the actual bounded fixed-head prefixes.
-- All application certificates come from the ordinary source rules.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Foundations.Prelude using (substRefl)
open import StrongCombinatory hiding (done; step)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryClassifiers as F
import CombinatoryPrefixMetadata as Meta
open Meta using (Domains; Domain; Result; arity; result-rank; family-head)
open import CombinatoryCatalogueSplit using (after-domain)
open import CombinatoryTupleAppend using (appendTel; extend-sub; appendTuple)
open import CombinatoryCatalogueNaturality using (mapTuple; retargetTuple)
open import CombinatoryTransport using (retargetAp; runAp-cong)
open import CombinatoryLogical using (El-cong)
import CombinatoryFamilyRepresentation as Representation
open Catalogue using (end; fixed; tail; TupleSpine; runTuple)
private variable Γ : Con

FamilyAppended : {Γ : Con} (h : B.Atom) (j : Fin (St.arity h)) → Set
FamilyAppended {Γ} h j = (σ : Sub Γ (end (Domains h j))) (x : Tm Γ)
  (px : tyOf x ≡ (arity h j , subTy (Domain h j) σ))
  (ds : TupleSpine (appendTel (Domains h j) (Domain h j))
    (extend-sub (Domains h j) (Domain h j) σ x px) (subTm (family-head h j) (eps {Γ = Γ})))
  (p : tyOf (runTuple (appendTel (Domains h j) (Domain h j))
      (extend-sub (Domains h j) (Domain h j) σ x px) (subTm (family-head h j) (eps {Γ = Γ})) ds)
    ≡ (zero , U (result-rank h j)))
  → El (result-rank h j) (runTuple (appendTel (Domains h j) (Domain h j))
      (extend-sub (Domains h j) (Domain h j) σ x px) (subTm (family-head h j) (eps {Γ = Γ})) ds) p
    ≡ subTy (Result h j) (pair σ x px)

decode-appended : (h : B.Atom) (j : Fin (St.arity h)) → FamilyAppended {Γ} h j
decode-appended (B.K a b) j = St.fin-cases (λ q → FamilyAppended (B.K a b) (q)) j
    (λ σ x px ds p → decode-exposure-full (B.K a b) (F.canonical (B.K a b))
      (fsuc (fzero)) (pair σ x px) ds p
      ∙ cong (λ C → subTy C (pair σ x px))
        (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fzero))) (Domain (B.K a b) (fzero)))}
          (after-domain (fixed (B.K a b) (F.canonical (B.K a b)))
            (tail (B.K a b) (F.canonical (B.K a b))) (fzero)))))
    (λ q0 → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (q))) q0
        (λ σ x px ds p → decode-exposure-full (B.K a b) (F.canonical (B.K a b))
          (fsuc (fsuc (fzero))) (pair σ x px) ds p
          ∙ cong (λ C → subTy C (pair σ x px))
            (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fzero)))) (Domain (B.K a b) (fsuc (fzero))))}
              (after-domain (fixed (B.K a b) (F.canonical (B.K a b)))
                (tail (B.K a b) (F.canonical (B.K a b))) (fsuc (fzero))))))
        (λ q1 → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (q)))) q1
            (λ σ x px ds p → decode-exposure-full (B.K a b) (F.canonical (B.K a b))
              (fsuc (fsuc (fsuc (fzero)))) (pair σ x px) ds p
              ∙ cong (λ C → subTy C (pair σ x px))
                (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fzero))))) (Domain (B.K a b) (fsuc (fsuc (fzero)))))}
                  (after-domain (fixed (B.K a b) (F.canonical (B.K a b)))
                    (tail (B.K a b) (F.canonical (B.K a b))) (fsuc (fsuc (fzero)))))))
            (λ q2 → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (q))))) q2
                (λ σ x px ds p → decode-exposure-full (B.K a b) (F.canonical (B.K a b))
                  (fsuc (fsuc (fsuc (fsuc (fzero))))) (pair σ x px) ds p
                  ∙ cong (λ C → subTy C (pair σ x px))
                    (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))))) (Domain (B.K a b) (fsuc (fsuc (fsuc (fzero))))))}
                      (after-domain (fixed (B.K a b) (F.canonical (B.K a b)))
                        (tail (B.K a b) (F.canonical (B.K a b))) (fsuc (fsuc (fsuc (fzero))))))))
                (λ ()))))
decode-appended (B.P a b) j = St.fin-cases (λ q → FamilyAppended (B.P a b) (q)) j
    (λ σ x px ds p → decode-exposure-full (B.P a b) (F.canonical (B.P a b))
      (fsuc (fzero)) (pair σ x px) ds p
      ∙ cong (λ C → subTy C (pair σ x px))
        (sym (substRefl {B = Ty (ext (end (Domains (B.P a b) (fzero))) (Domain (B.P a b) (fzero)))}
          (after-domain (fixed (B.P a b) (F.canonical (B.P a b)))
            (tail (B.P a b) (F.canonical (B.P a b))) (fzero)))))
    (λ q0 → St.fin-cases (λ q → FamilyAppended (B.P a b) (fsuc (q))) q0
        (λ σ x px ds p → decode-exposure-full (B.P a b) (F.canonical (B.P a b))
          (fsuc (fsuc (fzero))) (pair σ x px) ds p
          ∙ cong (λ C → subTy C (pair σ x px))
            (sym (substRefl {B = Ty (ext (end (Domains (B.P a b) (fsuc (fzero)))) (Domain (B.P a b) (fsuc (fzero))))}
              (after-domain (fixed (B.P a b) (F.canonical (B.P a b)))
                (tail (B.P a b) (F.canonical (B.P a b))) (fsuc (fzero))))))
        (λ ()))
decode-appended (B.S a b c) j = St.fin-cases (λ q → FamilyAppended (B.S a b c) (q)) j
    (λ σ x px ds p → decode-exposure-full (B.S a b c) (F.canonical (B.S a b c))
      (fsuc (fzero)) (pair σ x px) ds p
      ∙ cong (λ C → subTy C (pair σ x px))
        (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fzero))) (Domain (B.S a b c) (fzero)))}
          (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c)))
            (tail (B.S a b c) (F.canonical (B.S a b c))) (fzero)))))
    (λ q0 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (q))) q0
        (λ σ x px ds p → decode-exposure-full (B.S a b c) (F.canonical (B.S a b c))
          (fsuc (fsuc (fzero))) (pair σ x px) ds p
          ∙ cong (λ C → subTy C (pair σ x px))
            (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fzero)))) (Domain (B.S a b c) (fsuc (fzero))))}
              (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c)))
                (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fzero))))))
        (λ q1 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (q)))) q1
            (λ σ x px ds p → decode-exposure-full (B.S a b c) (F.canonical (B.S a b c))
              (fsuc (fsuc (fsuc (fzero)))) (pair σ x px) ds p
              ∙ cong (λ C → subTy C (pair σ x px))
                (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fzero))))) (Domain (B.S a b c) (fsuc (fsuc (fzero)))))}
                  (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c)))
                    (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fzero)))))))
            (λ q2 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (q))))) q2
                (λ σ x px ds p → decode-exposure-full (B.S a b c) (F.canonical (B.S a b c))
                  (fsuc (fsuc (fsuc (fsuc (fzero))))) (pair σ x px) ds p
                  ∙ cong (λ C → subTy C (pair σ x px))
                    (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero))))))}
                      (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c)))
                        (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fsuc (fzero))))))))
                (λ q3 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (q)))))) q3
                    (λ σ x px ds p → decode-exposure-full (B.S a b c) (F.canonical (B.S a b c))
                      (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (pair σ x px) ds p
                      ∙ cong (λ C → subTy C (pair σ x px))
                        (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))))}
                          (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c)))
                            (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fsuc (fsuc (fzero)))))))))
                    (λ q4 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) q4
                        (λ σ x px ds p → decode-exposure-full (B.S a b c) (F.canonical (B.S a b c))
                          (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (pair σ x px) ds p
                          ∙ cong (λ C → subTy C (pair σ x px))
                            (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))}
                              (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c)))
                                (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))))
                        (λ ()))))))
decode-appended (B.I1 a) j = St.fin-cases (λ q → FamilyAppended (B.I1 a) (q)) j
    (λ σ x px ds p → decode-exposure-full (B.I1 a) (F.canonical (B.I1 a))
      (fsuc (fzero)) (pair σ x px) ds p
      ∙ cong (λ C → subTy C (pair σ x px))
        (sym (substRefl {B = Ty (ext (end (Domains (B.I1 a) (fzero))) (Domain (B.I1 a) (fzero)))}
          (after-domain (fixed (B.I1 a) (F.canonical (B.I1 a)))
            (tail (B.I1 a) (F.canonical (B.I1 a))) (fzero)))))
    (λ q0 → St.fin-cases (λ q → FamilyAppended (B.I1 a) (fsuc (q))) q0
        (λ σ x px ds p → decode-exposure-full (B.I1 a) (F.canonical (B.I1 a))
          (fsuc (fsuc (fzero))) (pair σ x px) ds p
          ∙ cong (λ C → subTy C (pair σ x px))
            (sym (substRefl {B = Ty (ext (end (Domains (B.I1 a) (fsuc (fzero)))) (Domain (B.I1 a) (fsuc (fzero))))}
              (after-domain (fixed (B.I1 a) (F.canonical (B.I1 a)))
                (tail (B.I1 a) (F.canonical (B.I1 a))) (fsuc (fzero))))))
        (λ ()))
decode-appended (B.I6 a b) j = St.fin-cases (λ q → FamilyAppended (B.I6 a b) (q)) j
    (λ σ x px ds p → decode-exposure-full (B.I6 a b) (F.canonical (B.I6 a b))
      (fsuc (fzero)) (pair σ x px) ds p
      ∙ cong (λ C → subTy C (pair σ x px))
        (sym (substRefl {B = Ty (ext (end (Domains (B.I6 a b) (fzero))) (Domain (B.I6 a b) (fzero)))}
          (after-domain (fixed (B.I6 a b) (F.canonical (B.I6 a b)))
            (tail (B.I6 a b) (F.canonical (B.I6 a b))) (fzero)))))
    (λ ())
decode-appended (B.I7 a b) j = St.fin-cases (λ q → FamilyAppended (B.I7 a b) (q)) j
    (λ σ x px ds p → decode-exposure-full (B.I7 a b) (F.canonical (B.I7 a b))
      (fsuc (fzero)) (pair σ x px) ds p
      ∙ cong (λ C → subTy C (pair σ x px))
        (sym (substRefl {B = Ty (ext (end (Domains (B.I7 a b) (fzero))) (Domain (B.I7 a b) (fzero)))}
          (after-domain (fixed (B.I7 a b) (F.canonical (B.I7 a b)))
            (tail (B.I7 a b) (F.canonical (B.I7 a b))) (fzero)))))
    (λ q0 → St.fin-cases (λ q → FamilyAppended (B.I7 a b) (fsuc (q))) q0
        (λ σ x px ds p → decode-exposure-full (B.I7 a b) (F.canonical (B.I7 a b))
          (fsuc (fsuc (fzero))) (pair σ x px) ds p
          ∙ cong (λ C → subTy C (pair σ x px))
            (sym (substRefl {B = Ty (ext (end (Domains (B.I7 a b) (fsuc (fzero)))) (Domain (B.I7 a b) (fsuc (fzero))))}
              (after-domain (fixed (B.I7 a b) (F.canonical (B.I7 a b)))
                (tail (B.I7 a b) (F.canonical (B.I7 a b))) (fsuc (fzero))))))
        (λ ()))
decode-appended (B.P3 a b c) j = St.fin-cases (λ q → FamilyAppended (B.P3 a b c) (q)) j
    (λ σ x px ds p → decode-exposure-full (B.P3 a b c) (F.canonical (B.P3 a b c))
      (fsuc (fzero)) (pair σ x px) ds p
      ∙ cong (λ C → subTy C (pair σ x px))
        (sym (substRefl {B = Ty (ext (end (Domains (B.P3 a b c) (fzero))) (Domain (B.P3 a b c) (fzero)))}
          (after-domain (fixed (B.P3 a b c) (F.canonical (B.P3 a b c)))
            (tail (B.P3 a b c) (F.canonical (B.P3 a b c))) (fzero)))))
    (λ ())

module Applied {Γ : Con} (h : B.Atom) (j : Fin (St.arity h))
  (σ : Sub Γ (end (Domains h j))) where
  module Data = Meta.Applied {Γ} h j σ

  module Reindexed {Θ : Con} (τ : Sub Θ Γ) (x : Tm Θ)
    (px : tyOf x ≡ (arity h j , subTy (Domain h j) (comp σ τ)))
    (d : Ap (subTm Data.E τ) x) (pd : apTy d ≡ (zero , U (result-rank h j))) where
    private
      old-head : Tm Γ
      old-head = subTm (family-head h j) (eps {Γ = Γ})
      new-head : Tm Θ
      new-head = subTm (family-head h j) (eps {Γ = Θ})
      head-path : subTm old-head τ ≡ new-head
      head-path = tm-comp (family-head h j) (eps {Γ = Γ}) τ
        ∙ cong (subTm (family-head h j)) (eta-empty (comp (eps {Γ = Γ}) τ))
      mapped = mapTuple {Γ = Γ} {Θ = Θ} (Domains h j) σ old-head (fst Data.family-construction) τ
      aligned = retargetTuple {Γ = Θ} (Domains h j) (comp σ τ) (fst mapped) head-path
      ds = fst aligned
      prefix : Tm Θ
      prefix = runTuple (Domains h j) (comp σ τ) new-head ds
      prefix-path : subTm Data.E τ ≡ prefix
      prefix-path = snd mapped ∙ snd aligned
      d′ : Ap prefix x
      d′ = retargetAp d prefix-path refl
      application-path : runAp d ≡ runAp d′
      application-path = runAp-cong d d′ prefix-path refl refl
      appended = appendTuple {Γ = Θ} (Domains h j) (Domain h j) (comp σ τ) new-head x px ds d′
      all : Tm Θ
      all = runTuple (appendTel (Domains h j) (Domain h j))
        (extend-sub (Domains h j) (Domain h j) (comp σ τ) x px) new-head (fst appended)
      all-path : all ≡ runAp d
      all-path = snd appended ∙ sym application-path
      all-type : tyOf all ≡ (zero , U (result-rank h j))
      all-type = cong tyOf all-path ∙ pd

    decoded : ElApp d (result-rank h j) pd
      ≡ subTy (Result h j) (pair (comp σ τ) x px)
    decoded = El-cong (result-rank h j) (sym all-path) pd all-type
      ∙ decode-appended {Θ} h j (comp σ τ) x px (fst appended) all-type

  decode-family : {Θ : Con} (τ : Sub Θ Γ) (x : Tm Θ)
    (px : tyOf x ≡ (arity h j , subTy (Domain h j) (comp σ τ)))
    (d : Ap (subTm Data.E τ) x) (pd : apTy d ≡ (zero , U (result-rank h j)))
    → ElApp d (result-rank h j) pd ≡ subTy (Result h j) (pair (comp σ τ) x px)
  decode-family τ x px d pd = Reindexed.decoded τ x px d pd

  module Represented = Representation.Represented {Γ = Γ}
    (Domain h j) (Result h j) σ Data.D Data.E Data.pD Data.domain-decoded Data.pE-base decode-family

  pF : tyOf Data.head ≡ (max (suc (arity h j)) (result-rank h j) ,
    Pi (El (arity h j) Data.D Data.pD)
      (CombinatoryLogical.productFamily (arity h j) (result-rank h j)
        (Data.D , Data.pD) (Data.E , Represented.pE)))
  pF = Represented.pF Data.head Data.pHead

  -- `Represented.application-result Data.head x Data.pHead px` is the
  -- exact residual type path needed to compare ordinary Ap certificates.
