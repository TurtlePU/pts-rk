{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySchemeFamily where

-- Uniform source family decoding for the bounded prefix-sort classifiers.
-- The 42 finite h/k/j cases specialize the existing sort-tail decoder;
-- reindexing and the actual final application are then handled generically.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Foundations.Prelude using (substRefl)
open import StrongCombinatory hiding (done; step)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryClassifiers as F
import CombinatorySchemeMetadata as Meta
open Meta using (TelescopeOf; Domains; Domain; Result; arity; result-rank; family-head)
open import CombinatoryCatalogueSplit using (after-domain)
open import CombinatoryTupleAppend using (appendTel; extend-sub; appendTuple)
open import CombinatoryCatalogueNaturality using (mapTuple; retargetTuple)
open import CombinatoryTransport using (retargetAp; runAp-cong)
open import CombinatoryLogical using (El-cong)
import CombinatoryFamilyRepresentation as Representation
open Catalogue using (end; fold; TupleSpine; runTuple)
private variable Γ : Con

FamilyAppended : {Γ : Con} (h : B.Atom) (k : Fin (suc (St.arity h))) (ell : Nat) (j : Fin (St.index k)) → Set
FamilyAppended {Γ} h k ell j = (σ : Sub Γ (end (Domains h k j))) (x : Tm Γ)
  (px : tyOf x ≡ (arity h k j , subTy (Domain h k j) σ))
  (ds : TupleSpine (appendTel (Domains h k j) (Domain h k j))
    (extend-sub (Domains h k j) (Domain h k j) σ x px) (subTm (family-head h k ell j) (eps {Γ = Γ})))
  (p : tyOf (runTuple (appendTel (Domains h k j) (Domain h k j))
      (extend-sub (Domains h k j) (Domain h k j) σ x px) (subTm (family-head h k ell j) (eps {Γ = Γ})) ds)
    ≡ (zero , U (result-rank h k j)))
  → El (result-rank h k j) (runTuple (appendTel (Domains h k j) (Domain h k j))
      (extend-sub (Domains h k j) (Domain h k j) σ x px) (subTm (family-head h k ell j) (eps {Γ = Γ})) ds) p
    ≡ subTy (Result h k ell j) (pair σ x px)

decode-appended : (h : B.Atom) (k : Fin (suc (St.arity h))) (ell : Nat) (j : Fin (St.index k)) → FamilyAppended {Γ} h k ell j
decode-appended (B.K a b) k ell = St.fin-cases (λ q → (j : Fin (St.index (q))) → FamilyAppended (B.K a b) (q) ell j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → FamilyAppended (B.K a b) (fsuc (q)) ell j) q0
        (λ j → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fzero)) ell (q)) j
            (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
              (fsuc (fzero)) (fsuc (fzero)) ell (pair σ x px) ds p
              ∙ cong (λ C → subTy C (pair σ x px))
                (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fzero)) (fzero))) (Domain (B.K a b) (fsuc (fzero)) (fzero)))}
                  (after-domain (TelescopeOf (B.K a b) (fsuc (fzero))) (U ell) (fzero)))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → FamilyAppended (B.K a b) (fsuc (fsuc (q))) ell j) q1
            (λ j → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fzero))) ell (q)) j
                (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
                  (fsuc (fsuc (fzero))) (fsuc (fzero)) ell (pair σ x px) ds p
                  ∙ cong (λ C → subTy C (pair σ x px))
                    (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fzero))) (fzero))) (Domain (B.K a b) (fsuc (fsuc (fzero))) (fzero)))}
                      (after-domain (TelescopeOf (B.K a b) (fsuc (fsuc (fzero)))) (U ell) (fzero)))))
                (λ z0 → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fzero))) ell (fsuc (q))) z0
                    (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
                      (fsuc (fsuc (fzero))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                      ∙ cong (λ C → subTy C (pair σ x px))
                        (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Domain (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero))))}
                          (after-domain (TelescopeOf (B.K a b) (fsuc (fsuc (fzero)))) (U ell) (fsuc (fzero))))))
                    (λ ())))
            (λ q2 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (q)))))) → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (q)))) ell j) q2
                (λ j → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (fzero)))) ell (q)) j
                    (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
                      (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero)) ell (pair σ x px) ds p
                      ∙ cong (λ C → subTy C (pair σ x px))
                        (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero))) (Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero)))}
                          (after-domain (TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (U ell) (fzero)))))
                    (λ z0 → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (fzero)))) ell (fsuc (q))) z0
                        (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
                          (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                          ∙ cong (λ C → subTy C (pair σ x px))
                            (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero)))) (Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))))}
                              (after-domain (TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (U ell) (fsuc (fzero))))))
                        (λ z1 → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (fzero)))) ell (fsuc (fsuc (q)))) z1
                            (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
                              (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fsuc (fzero)))) ell (pair σ x px) ds p
                              ∙ cong (λ C → subTy C (pair σ x px))
                                (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero))))) (Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))))}
                                  (after-domain (TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (U ell) (fsuc (fsuc (fzero)))))))
                            (λ ()))))
                (λ q3 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (q))))))) → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (fsuc (q))))) ell j) q3
                    (λ j → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (q)) j
                        (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
                          (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero)) ell (pair σ x px) ds p
                          ∙ cong (λ C → subTy C (pair σ x px))
                            (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero))) (Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)))}
                              (after-domain (TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (U ell) (fzero)))))
                        (λ z0 → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (fsuc (q))) z0
                            (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
                              (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                              ∙ cong (λ C → subTy C (pair σ x px))
                                (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero)))) (Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))))}
                                  (after-domain (TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (U ell) (fsuc (fzero))))))
                            (λ z1 → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (fsuc (fsuc (q)))) z1
                                (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
                                  (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero)))) ell (pair σ x px) ds p
                                  ∙ cong (λ C → subTy C (pair σ x px))
                                    (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero))))) (Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))))}
                                      (after-domain (TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (U ell) (fsuc (fsuc (fzero)))))))
                                (λ z2 → St.fin-cases (λ q → FamilyAppended (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (fsuc (fsuc (fsuc (q))))) z2
                                    (λ σ x px ds p → decode-exposure-sort (B.K a b) (F.canonical (B.K a b))
                                      (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (pair σ x px) ds p
                                      ∙ cong (λ C → subTy C (pair σ x px))
                                        (sym (substRefl {B = Ty (ext (end (Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero)))))) (Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))))}
                                          (after-domain (TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (U ell) (fsuc (fsuc (fsuc (fzero))))))))
                                    (λ ())))))
                    (λ ())))))
decode-appended (B.P a b) k ell = St.fin-cases (λ q → (j : Fin (St.index (q))) → FamilyAppended (B.P a b) (q) ell j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → FamilyAppended (B.P a b) (fsuc (q)) ell j) q0
        (λ j → St.fin-cases (λ q → FamilyAppended (B.P a b) (fsuc (fzero)) ell (q)) j
            (λ σ x px ds p → decode-exposure-sort (B.P a b) (F.canonical (B.P a b))
              (fsuc (fzero)) (fsuc (fzero)) ell (pair σ x px) ds p
              ∙ cong (λ C → subTy C (pair σ x px))
                (sym (substRefl {B = Ty (ext (end (Domains (B.P a b) (fsuc (fzero)) (fzero))) (Domain (B.P a b) (fsuc (fzero)) (fzero)))}
                  (after-domain (TelescopeOf (B.P a b) (fsuc (fzero))) (U ell) (fzero)))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → FamilyAppended (B.P a b) (fsuc (fsuc (q))) ell j) q1
            (λ j → St.fin-cases (λ q → FamilyAppended (B.P a b) (fsuc (fsuc (fzero))) ell (q)) j
                (λ σ x px ds p → decode-exposure-sort (B.P a b) (F.canonical (B.P a b))
                  (fsuc (fsuc (fzero))) (fsuc (fzero)) ell (pair σ x px) ds p
                  ∙ cong (λ C → subTy C (pair σ x px))
                    (sym (substRefl {B = Ty (ext (end (Domains (B.P a b) (fsuc (fsuc (fzero))) (fzero))) (Domain (B.P a b) (fsuc (fsuc (fzero))) (fzero)))}
                      (after-domain (TelescopeOf (B.P a b) (fsuc (fsuc (fzero)))) (U ell) (fzero)))))
                (λ z0 → St.fin-cases (λ q → FamilyAppended (B.P a b) (fsuc (fsuc (fzero))) ell (fsuc (q))) z0
                    (λ σ x px ds p → decode-exposure-sort (B.P a b) (F.canonical (B.P a b))
                      (fsuc (fsuc (fzero))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                      ∙ cong (λ C → subTy C (pair σ x px))
                        (sym (substRefl {B = Ty (ext (end (Domains (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Domain (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero))))}
                          (after-domain (TelescopeOf (B.P a b) (fsuc (fsuc (fzero)))) (U ell) (fsuc (fzero))))))
                    (λ ())))
            (λ ())))
decode-appended (B.S a b c) k ell = St.fin-cases (λ q → (j : Fin (St.index (q))) → FamilyAppended (B.S a b c) (q) ell j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → FamilyAppended (B.S a b c) (fsuc (q)) ell j) q0
        (λ j → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fzero)) ell (q)) j
            (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
              (fsuc (fzero)) (fsuc (fzero)) ell (pair σ x px) ds p
              ∙ cong (λ C → subTy C (pair σ x px))
                (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fzero)) (fzero))) (Domain (B.S a b c) (fsuc (fzero)) (fzero)))}
                  (after-domain (TelescopeOf (B.S a b c) (fsuc (fzero))) (U ell) (fzero)))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → FamilyAppended (B.S a b c) (fsuc (fsuc (q))) ell j) q1
            (λ j → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fzero))) ell (q)) j
                (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                  (fsuc (fsuc (fzero))) (fsuc (fzero)) ell (pair σ x px) ds p
                  ∙ cong (λ C → subTy C (pair σ x px))
                    (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fzero))) (fzero))) (Domain (B.S a b c) (fsuc (fsuc (fzero))) (fzero)))}
                      (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fzero)))) (U ell) (fzero)))))
                (λ z0 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fzero))) ell (fsuc (q))) z0
                    (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                      (fsuc (fsuc (fzero))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                      ∙ cong (λ C → subTy C (pair σ x px))
                        (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Domain (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero))))}
                          (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fzero)))) (U ell) (fsuc (fzero))))))
                    (λ ())))
            (λ q2 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (q)))))) → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (q)))) ell j) q2
                (λ j → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) ell (q)) j
                    (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                      (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero)) ell (pair σ x px) ds p
                      ∙ cong (λ C → subTy C (pair σ x px))
                        (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero)))}
                          (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (U ell) (fzero)))))
                    (λ z0 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) ell (fsuc (q))) z0
                        (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                          (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                          ∙ cong (λ C → subTy C (pair σ x px))
                            (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero)))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))))}
                              (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (U ell) (fsuc (fzero))))))
                        (λ z1 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) ell (fsuc (fsuc (q)))) z1
                            (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                              (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fsuc (fzero)))) ell (pair σ x px) ds p
                              ∙ cong (λ C → subTy C (pair σ x px))
                                (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))))}
                                  (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (U ell) (fsuc (fsuc (fzero)))))))
                            (λ ()))))
                (λ q3 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (q))))))) → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (q))))) ell j) q3
                    (λ j → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (q)) j
                        (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                          (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero)) ell (pair σ x px) ds p
                          ∙ cong (λ C → subTy C (pair σ x px))
                            (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)))}
                              (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (U ell) (fzero)))))
                        (λ z0 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (fsuc (q))) z0
                            (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                              (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                              ∙ cong (λ C → subTy C (pair σ x px))
                                (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero)))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))))}
                                  (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (U ell) (fsuc (fzero))))))
                            (λ z1 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (fsuc (fsuc (q)))) z1
                                (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                  (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero)))) ell (pair σ x px) ds p
                                  ∙ cong (λ C → subTy C (pair σ x px))
                                    (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))))}
                                      (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (U ell) (fsuc (fsuc (fzero)))))))
                                (λ z2 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (fsuc (fsuc (fsuc (q))))) z2
                                    (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                      (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (pair σ x px) ds p
                                      ∙ cong (λ C → subTy C (pair σ x px))
                                        (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero)))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))))}
                                          (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (U ell) (fsuc (fsuc (fsuc (fzero))))))))
                                    (λ ())))))
                    (λ q4 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (fsuc (q)))))))) → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (q)))))) ell j) q4
                        (λ j → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) ell (q)) j
                            (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                              (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero)) ell (pair σ x px) ds p
                              ∙ cong (λ C → subTy C (pair σ x px))
                                (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero)))}
                                  (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (U ell) (fzero)))))
                            (λ z0 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) ell (fsuc (q))) z0
                                (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                  (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                                  ∙ cong (λ C → subTy C (pair σ x px))
                                    (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero)))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero))))}
                                      (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (U ell) (fsuc (fzero))))))
                                (λ z1 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) ell (fsuc (fsuc (q)))) z1
                                    (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                      (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero)))) ell (pair σ x px) ds p
                                      ∙ cong (λ C → subTy C (pair σ x px))
                                        (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero)))))}
                                          (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (U ell) (fsuc (fsuc (fzero)))))))
                                    (λ z2 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) ell (fsuc (fsuc (fsuc (q))))) z2
                                        (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                          (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (pair σ x px) ds p
                                          ∙ cong (λ C → subTy C (pair σ x px))
                                            (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero)))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero))))))}
                                              (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (U ell) (fsuc (fsuc (fsuc (fzero))))))))
                                        (λ z3 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) ell (fsuc (fsuc (fsuc (fsuc (q)))))) z3
                                            (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                              (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) ell (pair σ x px) ds p
                                              ∙ cong (λ C → subTy C (pair σ x px))
                                                (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))))}
                                                  (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (U ell) (fsuc (fsuc (fsuc (fsuc (fzero)))))))))
                                            (λ ()))))))
                        (λ q5 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))))) → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) ell j) q5
                            (λ j → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) ell (q)) j
                                (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                  (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero)) ell (pair σ x px) ds p
                                  ∙ cong (λ C → subTy C (pair σ x px))
                                    (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero)))}
                                      (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (U ell) (fzero)))))
                                (λ z0 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) ell (fsuc (q))) z0
                                    (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                      (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                                      ∙ cong (λ C → subTy C (pair σ x px))
                                        (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero)))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero))))}
                                          (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (U ell) (fsuc (fzero))))))
                                    (λ z1 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) ell (fsuc (fsuc (q)))) z1
                                        (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                          (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero)))) ell (pair σ x px) ds p
                                          ∙ cong (λ C → subTy C (pair σ x px))
                                            (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero)))))}
                                              (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (U ell) (fsuc (fsuc (fzero)))))))
                                        (λ z2 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) ell (fsuc (fsuc (fsuc (q))))) z2
                                            (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                              (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero))))) ell (pair σ x px) ds p
                                              ∙ cong (λ C → subTy C (pair σ x px))
                                                (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero)))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero))))))}
                                                  (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (U ell) (fsuc (fsuc (fsuc (fzero))))))))
                                            (λ z3 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) ell (fsuc (fsuc (fsuc (fsuc (q)))))) z3
                                                (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                                  (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) ell (pair σ x px) ds p
                                                  ∙ cong (λ C → subTy C (pair σ x px))
                                                    (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))))}
                                                      (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (U ell) (fsuc (fsuc (fsuc (fsuc (fzero)))))))))
                                                (λ z4 → St.fin-cases (λ q → FamilyAppended (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) ell (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) z4
                                                    (λ σ x px ds p → decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c))
                                                      (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) ell (pair σ x px) ds p
                                                      ∙ cong (λ C → subTy C (pair σ x px))
                                                        (sym (substRefl {B = Ty (ext (end (Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))}
                                                          (after-domain (TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (U ell) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))))
                                                    (λ ())))))))
                            (λ ())))))))
decode-appended (B.I1 a) k ell = St.fin-cases (λ q → (j : Fin (St.index (q))) → FamilyAppended (B.I1 a) (q) ell j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → FamilyAppended (B.I1 a) (fsuc (q)) ell j) q0
        (λ j → St.fin-cases (λ q → FamilyAppended (B.I1 a) (fsuc (fzero)) ell (q)) j
            (λ σ x px ds p → decode-exposure-sort (B.I1 a) (F.canonical (B.I1 a))
              (fsuc (fzero)) (fsuc (fzero)) ell (pair σ x px) ds p
              ∙ cong (λ C → subTy C (pair σ x px))
                (sym (substRefl {B = Ty (ext (end (Domains (B.I1 a) (fsuc (fzero)) (fzero))) (Domain (B.I1 a) (fsuc (fzero)) (fzero)))}
                  (after-domain (TelescopeOf (B.I1 a) (fsuc (fzero))) (U ell) (fzero)))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → FamilyAppended (B.I1 a) (fsuc (fsuc (q))) ell j) q1
            (λ j → St.fin-cases (λ q → FamilyAppended (B.I1 a) (fsuc (fsuc (fzero))) ell (q)) j
                (λ σ x px ds p → decode-exposure-sort (B.I1 a) (F.canonical (B.I1 a))
                  (fsuc (fsuc (fzero))) (fsuc (fzero)) ell (pair σ x px) ds p
                  ∙ cong (λ C → subTy C (pair σ x px))
                    (sym (substRefl {B = Ty (ext (end (Domains (B.I1 a) (fsuc (fsuc (fzero))) (fzero))) (Domain (B.I1 a) (fsuc (fsuc (fzero))) (fzero)))}
                      (after-domain (TelescopeOf (B.I1 a) (fsuc (fsuc (fzero)))) (U ell) (fzero)))))
                (λ z0 → St.fin-cases (λ q → FamilyAppended (B.I1 a) (fsuc (fsuc (fzero))) ell (fsuc (q))) z0
                    (λ σ x px ds p → decode-exposure-sort (B.I1 a) (F.canonical (B.I1 a))
                      (fsuc (fsuc (fzero))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                      ∙ cong (λ C → subTy C (pair σ x px))
                        (sym (substRefl {B = Ty (ext (end (Domains (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Domain (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero))))}
                          (after-domain (TelescopeOf (B.I1 a) (fsuc (fsuc (fzero)))) (U ell) (fsuc (fzero))))))
                    (λ ())))
            (λ ())))
decode-appended (B.I6 a b) k ell = St.fin-cases (λ q → (j : Fin (St.index (q))) → FamilyAppended (B.I6 a b) (q) ell j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → FamilyAppended (B.I6 a b) (fsuc (q)) ell j) q0
        (λ j → St.fin-cases (λ q → FamilyAppended (B.I6 a b) (fsuc (fzero)) ell (q)) j
            (λ σ x px ds p → decode-exposure-sort (B.I6 a b) (F.canonical (B.I6 a b))
              (fsuc (fzero)) (fsuc (fzero)) ell (pair σ x px) ds p
              ∙ cong (λ C → subTy C (pair σ x px))
                (sym (substRefl {B = Ty (ext (end (Domains (B.I6 a b) (fsuc (fzero)) (fzero))) (Domain (B.I6 a b) (fsuc (fzero)) (fzero)))}
                  (after-domain (TelescopeOf (B.I6 a b) (fsuc (fzero))) (U ell) (fzero)))))
            (λ ()))
        (λ ()))
decode-appended (B.I7 a b) k ell = St.fin-cases (λ q → (j : Fin (St.index (q))) → FamilyAppended (B.I7 a b) (q) ell j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → FamilyAppended (B.I7 a b) (fsuc (q)) ell j) q0
        (λ j → St.fin-cases (λ q → FamilyAppended (B.I7 a b) (fsuc (fzero)) ell (q)) j
            (λ σ x px ds p → decode-exposure-sort (B.I7 a b) (F.canonical (B.I7 a b))
              (fsuc (fzero)) (fsuc (fzero)) ell (pair σ x px) ds p
              ∙ cong (λ C → subTy C (pair σ x px))
                (sym (substRefl {B = Ty (ext (end (Domains (B.I7 a b) (fsuc (fzero)) (fzero))) (Domain (B.I7 a b) (fsuc (fzero)) (fzero)))}
                  (after-domain (TelescopeOf (B.I7 a b) (fsuc (fzero))) (U ell) (fzero)))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → FamilyAppended (B.I7 a b) (fsuc (fsuc (q))) ell j) q1
            (λ j → St.fin-cases (λ q → FamilyAppended (B.I7 a b) (fsuc (fsuc (fzero))) ell (q)) j
                (λ σ x px ds p → decode-exposure-sort (B.I7 a b) (F.canonical (B.I7 a b))
                  (fsuc (fsuc (fzero))) (fsuc (fzero)) ell (pair σ x px) ds p
                  ∙ cong (λ C → subTy C (pair σ x px))
                    (sym (substRefl {B = Ty (ext (end (Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fzero))) (Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fzero)))}
                      (after-domain (TelescopeOf (B.I7 a b) (fsuc (fsuc (fzero)))) (U ell) (fzero)))))
                (λ z0 → St.fin-cases (λ q → FamilyAppended (B.I7 a b) (fsuc (fsuc (fzero))) ell (fsuc (q))) z0
                    (λ σ x px ds p → decode-exposure-sort (B.I7 a b) (F.canonical (B.I7 a b))
                      (fsuc (fsuc (fzero))) (fsuc (fsuc (fzero))) ell (pair σ x px) ds p
                      ∙ cong (λ C → subTy C (pair σ x px))
                        (sym (substRefl {B = Ty (ext (end (Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero))))}
                          (after-domain (TelescopeOf (B.I7 a b) (fsuc (fsuc (fzero)))) (U ell) (fsuc (fzero))))))
                    (λ ())))
            (λ ())))
decode-appended (B.P3 a b c) k ell = St.fin-cases (λ q → (j : Fin (St.index (q))) → FamilyAppended (B.P3 a b c) (q) ell j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → FamilyAppended (B.P3 a b c) (fsuc (q)) ell j) q0
        (λ j → St.fin-cases (λ q → FamilyAppended (B.P3 a b c) (fsuc (fzero)) ell (q)) j
            (λ σ x px ds p → decode-exposure-sort (B.P3 a b c) (F.canonical (B.P3 a b c))
              (fsuc (fzero)) (fsuc (fzero)) ell (pair σ x px) ds p
              ∙ cong (λ C → subTy C (pair σ x px))
                (sym (substRefl {B = Ty (ext (end (Domains (B.P3 a b c) (fsuc (fzero)) (fzero))) (Domain (B.P3 a b c) (fsuc (fzero)) (fzero)))}
                  (after-domain (TelescopeOf (B.P3 a b c) (fsuc (fzero))) (U ell) (fzero)))))
            (λ ()))
        (λ ()))

module Applied {Γ : Con} (h : B.Atom) (k : Fin (suc (St.arity h))) (ell : Nat)
  (j : Fin (St.index k)) (f : Tm empty)
  (pf : tyOf f ≡ (St.product-rank (St.take-ranks (St.domain-ranks h) k) zero , fold (TelescopeOf h k) (U ell)))
  (σ : Sub Γ (end (Domains h k j))) where
  module Data = Meta.Applied {Γ} h k ell j f pf σ

  module Reindexed {Θ : Con} (τ : Sub Θ Γ) (x : Tm Θ)
    (px : tyOf x ≡ (arity h k j , subTy (Domain h k j) (comp σ τ)))
    (d : Ap (subTm Data.E τ) x) (pd : apTy d ≡ (zero , U (result-rank h k j))) where
    private
      old-head : Tm Γ
      old-head = subTm (family-head h k ell j) (eps {Γ = Γ})
      new-head : Tm Θ
      new-head = subTm (family-head h k ell j) (eps {Γ = Θ})
      head-path : subTm old-head τ ≡ new-head
      head-path = tm-comp (family-head h k ell j) (eps {Γ = Γ}) τ
        ∙ cong (subTm (family-head h k ell j)) (eta-empty (comp (eps {Γ = Γ}) τ))
      mapped = mapTuple {Γ = Γ} {Θ = Θ} (Domains h k j) σ old-head (fst Data.family-construction) τ
      aligned = retargetTuple {Γ = Θ} (Domains h k j) (comp σ τ) (fst mapped) head-path
      ds = fst aligned
      prefix : Tm Θ
      prefix = runTuple (Domains h k j) (comp σ τ) new-head ds
      prefix-path : subTm Data.E τ ≡ prefix
      prefix-path = snd mapped ∙ snd aligned
      d′ : Ap prefix x
      d′ = retargetAp d prefix-path refl
      application-path : runAp d ≡ runAp d′
      application-path = runAp-cong d d′ prefix-path refl refl
      appended = appendTuple {Γ = Θ} (Domains h k j) (Domain h k j) (comp σ τ) new-head x px ds d′
      all : Tm Θ
      all = runTuple (appendTel (Domains h k j) (Domain h k j))
        (extend-sub (Domains h k j) (Domain h k j) (comp σ τ) x px) new-head (fst appended)
      all-path : all ≡ runAp d
      all-path = snd appended ∙ sym application-path
      all-type : tyOf all ≡ (zero , U (result-rank h k j))
      all-type = cong tyOf all-path ∙ pd

    decoded : ElApp d (result-rank h k j) pd
      ≡ subTy (Result h k ell j) (pair (comp σ τ) x px)
    decoded = El-cong (result-rank h k j) (sym all-path) pd all-type
      ∙ decode-appended {Θ} h k ell j (comp σ τ) x px (fst appended) all-type

  decode-family : {Θ : Con} (τ : Sub Θ Γ) (x : Tm Θ)
    (px : tyOf x ≡ (arity h k j , subTy (Domain h k j) (comp σ τ)))
    (d : Ap (subTm Data.E τ) x) (pd : apTy d ≡ (zero , U (result-rank h k j)))
    → ElApp d (result-rank h k j) pd ≡ subTy (Result h k ell j) (pair (comp σ τ) x px)
  decode-family τ x px d pd = Reindexed.decoded τ x px d pd

  module Represented = Representation.Represented {Γ = Γ}
    (Domain h k j) (Result h k ell j) σ Data.D Data.E Data.pD Data.domain-decoded Data.pE-base decode-family

  pF : tyOf Data.head ≡ (max (suc (arity h k j)) (result-rank h k j) ,
    Pi (El (arity h k j) Data.D Data.pD)
      (CombinatoryLogical.productFamily (arity h k j) (result-rank h k j)
        (Data.D , Data.pD) (Data.E , Represented.pE)))
  pF = Represented.pF Data.head Data.pHead

  -- `Represented.application-result Data.head x Data.pHead px` is the
  -- exact residual type path needed to compare ordinary Ap certificates.
