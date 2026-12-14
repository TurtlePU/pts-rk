{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCatalogueCertificates where

-- Fixed classifier programs have actual source decoding certificates, also
-- for every bounded exposure scheme. The zero-prefix decoder used below is
-- an instance of the existing guarded source equation, not a new source law.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (tt)
import CatalogueBasis as B
import SCanonical as SC
import SGuardIrrelevance as SG
import CatalogueStages as St
open import StrongCombinatory
import CombinatoryClassifiers as F
import CombinatoryAnnotatedCode as Code
import AnnotatedCombinatorySource as A
import CombinatoryClassifierCertificate as CC
import CombinatoryCatalogueApplication as Apps
import CombinatoryPrefixReannotation as P
import CombinatoryCatalogueClosure as Closure
open import CombinatoryLogical using (El-cong)
private module S = A.CatalogueSource

Encoding : Tm empty → RankedTy empty → Set
Encoding t (r , D) = Σ (tyOf t ≡ (zero , U r)) (λ p → El r t p ≡ D)

private
  closed-sub : (t : Tm empty) → subTm t eps ≡ t
  closed-sub t = cong (subTm t) (sym (eta-empty (id {Γ = empty}))) ∙ tm-id t

  closed-sorted : ∀ {r} (t : Tm empty) → tyOf t ≡ (zero , U r)
    → tyOf (subTm t eps) ≡ (zero , U r)
  closed-sorted {r} t p = cong (λ X → subRanked X (eps {Γ = empty})) p ∙ λ i → zero , U-sub r eps i

  from-closed-decoder : ∀ {r} (t : Tm empty) (D : Ty empty r)
    (p : tyOf t ≡ (zero , U r))
    → El r (subTm t eps) (closed-sorted t p) ≡ subTy D id → Encoding t (r , D)
  from-closed-decoder {r} t D p d = p ,
    sym (El-cong r (closed-sub t) (closed-sorted t p) p) ∙ d ∙ ty-id D

SortEncoding : (h : B.Atom) → Fin (suc (St.arity h)) → Nat → Set
SortEncoding h k d = Encoding (exposure (St.sort-tail h k fzero d) (F.canonical h))
  (Closure.cutType (Catalogue.fixed h (F.canonical h)) k d)

sort-zero : (h : B.Atom) (k : Fin (suc (St.arity h))) (d : Nat) → SortEncoding h k d
sort-zero (B.K a b) k d = St.fin-cases (λ k → SortEncoding (B.K a b) k d) k
  (from-closed-decoder (exposure (St.sort-tail (B.K a b) (fzero) fzero d) (F.canonical (B.K a b))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.K a b) (F.canonical (B.K a b))) (fzero)) (U d)) refl
      (decode-exposure-sort (B.K a b) (F.canonical (B.K a b)) (fzero) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.K a b) (fzero) fzero d) (F.canonical (B.K a b))) refl)))
  (λ j → from-closed-decoder (exposure (St.sort-tail (B.K a b) (fsuc j) fzero d) (F.canonical (B.K a b))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.K a b) (F.canonical (B.K a b))) (fsuc j)) (U d)) refl
      (decode-exposure-sort (B.K a b) (F.canonical (B.K a b)) (fsuc j) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.K a b) (fsuc j) fzero d) (F.canonical (B.K a b))) refl)))
sort-zero (B.P a b) k d = St.fin-cases (λ k → SortEncoding (B.P a b) k d) k
  (from-closed-decoder (exposure (St.sort-tail (B.P a b) (fzero) fzero d) (F.canonical (B.P a b))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.P a b) (F.canonical (B.P a b))) (fzero)) (U d)) refl
      (decode-exposure-sort (B.P a b) (F.canonical (B.P a b)) (fzero) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.P a b) (fzero) fzero d) (F.canonical (B.P a b))) refl)))
  (λ j → from-closed-decoder (exposure (St.sort-tail (B.P a b) (fsuc j) fzero d) (F.canonical (B.P a b))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.P a b) (F.canonical (B.P a b))) (fsuc j)) (U d)) refl
      (decode-exposure-sort (B.P a b) (F.canonical (B.P a b)) (fsuc j) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.P a b) (fsuc j) fzero d) (F.canonical (B.P a b))) refl)))
sort-zero (B.S a b c) k d = St.fin-cases (λ k → SortEncoding (B.S a b c) k d) k
  (from-closed-decoder (exposure (St.sort-tail (B.S a b c) (fzero) fzero d) (F.canonical (B.S a b c))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.S a b c) (F.canonical (B.S a b c))) (fzero)) (U d)) refl
      (decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c)) (fzero) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.S a b c) (fzero) fzero d) (F.canonical (B.S a b c))) refl)))
  (λ j → from-closed-decoder (exposure (St.sort-tail (B.S a b c) (fsuc j) fzero d) (F.canonical (B.S a b c))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.S a b c) (F.canonical (B.S a b c))) (fsuc j)) (U d)) refl
      (decode-exposure-sort (B.S a b c) (F.canonical (B.S a b c)) (fsuc j) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.S a b c) (fsuc j) fzero d) (F.canonical (B.S a b c))) refl)))
sort-zero (B.I1 a) k d = St.fin-cases (λ k → SortEncoding (B.I1 a) k d) k
  (from-closed-decoder (exposure (St.sort-tail (B.I1 a) (fzero) fzero d) (F.canonical (B.I1 a))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.I1 a) (F.canonical (B.I1 a))) (fzero)) (U d)) refl
      (decode-exposure-sort (B.I1 a) (F.canonical (B.I1 a)) (fzero) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.I1 a) (fzero) fzero d) (F.canonical (B.I1 a))) refl)))
  (λ j → from-closed-decoder (exposure (St.sort-tail (B.I1 a) (fsuc j) fzero d) (F.canonical (B.I1 a))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.I1 a) (F.canonical (B.I1 a))) (fsuc j)) (U d)) refl
      (decode-exposure-sort (B.I1 a) (F.canonical (B.I1 a)) (fsuc j) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.I1 a) (fsuc j) fzero d) (F.canonical (B.I1 a))) refl)))
sort-zero (B.I6 a b) k d = St.fin-cases (λ k → SortEncoding (B.I6 a b) k d) k
  (from-closed-decoder (exposure (St.sort-tail (B.I6 a b) (fzero) fzero d) (F.canonical (B.I6 a b))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.I6 a b) (F.canonical (B.I6 a b))) (fzero)) (U d)) refl
      (decode-exposure-sort (B.I6 a b) (F.canonical (B.I6 a b)) (fzero) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.I6 a b) (fzero) fzero d) (F.canonical (B.I6 a b))) refl)))
  (λ j → from-closed-decoder (exposure (St.sort-tail (B.I6 a b) (fsuc j) fzero d) (F.canonical (B.I6 a b))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.I6 a b) (F.canonical (B.I6 a b))) (fsuc j)) (U d)) refl
      (decode-exposure-sort (B.I6 a b) (F.canonical (B.I6 a b)) (fsuc j) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.I6 a b) (fsuc j) fzero d) (F.canonical (B.I6 a b))) refl)))
sort-zero (B.I7 a b) k d = St.fin-cases (λ k → SortEncoding (B.I7 a b) k d) k
  (from-closed-decoder (exposure (St.sort-tail (B.I7 a b) (fzero) fzero d) (F.canonical (B.I7 a b))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.I7 a b) (F.canonical (B.I7 a b))) (fzero)) (U d)) refl
      (decode-exposure-sort (B.I7 a b) (F.canonical (B.I7 a b)) (fzero) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.I7 a b) (fzero) fzero d) (F.canonical (B.I7 a b))) refl)))
  (λ j → from-closed-decoder (exposure (St.sort-tail (B.I7 a b) (fsuc j) fzero d) (F.canonical (B.I7 a b))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.I7 a b) (F.canonical (B.I7 a b))) (fsuc j)) (U d)) refl
      (decode-exposure-sort (B.I7 a b) (F.canonical (B.I7 a b)) (fsuc j) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.I7 a b) (fsuc j) fzero d) (F.canonical (B.I7 a b))) refl)))
sort-zero (B.P3 a b c) k d = St.fin-cases (λ k → SortEncoding (B.P3 a b c) k d) k
  (from-closed-decoder (exposure (St.sort-tail (B.P3 a b c) (fzero) fzero d) (F.canonical (B.P3 a b c))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.P3 a b c) (F.canonical (B.P3 a b c))) (fzero)) (U d)) refl
      (decode-exposure-sort (B.P3 a b c) (F.canonical (B.P3 a b c)) (fzero) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.P3 a b c) (fzero) fzero d) (F.canonical (B.P3 a b c))) refl)))
  (λ j → from-closed-decoder (exposure (St.sort-tail (B.P3 a b c) (fsuc j) fzero d) (F.canonical (B.P3 a b c))) (Catalogue.fold (Catalogue.prefix (Catalogue.fixed (B.P3 a b c) (F.canonical (B.P3 a b c))) (fsuc j)) (U d)) refl
      (decode-exposure-sort (B.P3 a b c) (F.canonical (B.P3 a b c)) (fsuc j) fzero d id tt (closed-sorted (exposure (St.sort-tail (B.P3 a b c) (fsuc j) fzero d) (F.canonical (B.P3 a b c))) refl)))

scheme-encoding : (s : St.Scheme)
  → Encoding (A.catalogue-closed (Code.stage (St.classifier-code s)))
      (tyOf (A.catalogue-closed (Code.stage s)))
scheme-encoding (St.full h e) = sort-zero h e (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e)
scheme-encoding s@(St.sort-tail h k e d) = subst
  (Encoding (A.catalogue-closed (Code.stage (St.classifier-code s))))
  (sym (Closure.cut-compose (Catalogue.fixed h (F.canonical h)) k e
    (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e)))
  (sort-zero h (St.prefix-index k e) (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e))
scheme-encoding s@(St.domain-prefix h j e) = subst
  (Encoding (A.catalogue-closed (Code.stage (St.classifier-code s))))
  (sym (Closure.domain-cut (Catalogue.fixed h (F.canonical h)) j e
    (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j)
      (St.domain-rank (St.domain-ranks h) j) e)))
  (sort-zero h (St.domain-prefix-index j e)
    (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j)
      (St.domain-rank (St.domain-ranks h) j) e))

private
  basis-classifies : (h : B.Atom)
    → tyOf (Apps.basis-subject h (F.canonical h))
      ≡ (B.rank h , El (B.rank h) (F.code h) (F.code-typed h))
  basis-classifies h = Apps.basis-sorted h (F.canonical h) ∙ λ i → B.rank h , sym (F.code-decodes h) i

private
  certify : (h : Code.CatalogueAtom) (D : Ty empty (Code.catalogue-rank h))
    → tyOf (A.catalogue-closed h) ≡ (Code.catalogue-rank h , D)
    → (v : Tm empty) → S.Realizes S.empty (Code.classifier-program h) v
    → Encoding v (Code.catalogue-rank h , D)
    → CC.ClassifierCertificate h (Code.classifier-program h)
  certify h D ht v rv enc = record
    { value = v
    ; realizes = rv
    ; sorted = fst enc
    ; classifies = ht ∙ λ i → Code.catalogue-rank h , sym (snd enc) i
    }

private
  record Flexible (h : Code.CatalogueAtom) (r : Nat) : Set where
    field
      value : Tm empty
      realizes : S.Realizes S.empty (Code.classifier-program h) value
      sorted : tyOf value ≡ (zero , U r)
      classifies : tyOf (A.catalogue-closed h) ≡ (r , El r value sorted)

  pack : (h : Code.CatalogueAtom) → Flexible h (Code.catalogue-rank h)
    → CC.ClassifierCertificate h (Code.classifier-program h)
  pack h x = record
    { value = Flexible.value x
    ; realizes = Flexible.realizes x
    ; sorted = Flexible.sorted x
    ; classifies = Flexible.classifies x
    }

  basis-rank : (h : B.Atom) → Code.catalogue-rank (P.label (P.original h)) ≡ B.rank h
  basis-program : (h : B.Atom) → Code.classifier-program (P.label (P.original h)) ≡ S.atom (Code.classifier h)
  basis-subject : (h : B.Atom) → A.catalogue-closed (P.label (P.original h)) ≡ Apps.basis-subject h (F.canonical h)
  basis-rank (B.K a b) = refl
  basis-rank (B.P a b) = refl
  basis-rank (B.S a b c) = refl
  basis-rank (B.I1 a) = refl
  basis-rank (B.I6 a b) = refl
  basis-rank (B.I7 a b) = refl
  basis-rank (B.P3 a b c) = refl
  basis-program (B.K a b) = refl
  basis-program (B.P a b) = refl
  basis-program (B.S a b c) = refl
  basis-program (B.I1 a) = refl
  basis-program (B.I6 a b) = refl
  basis-program (B.I7 a b) = refl
  basis-program (B.P3 a b c) = refl
  basis-subject (B.K a b) = refl
  basis-subject (B.P a b) = refl
  basis-subject (B.S a b c) = SG.S-guard-independent a b c
    (SC.Canonical.canonical a b c) (F.canonical (B.S a b c))
  basis-subject (B.I1 a) = refl
  basis-subject (B.I6 a b) = refl
  basis-subject (B.I7 a b) = refl
  basis-subject (B.P3 a b c) = refl

  basis-flexible : (h : B.Atom) → Flexible (P.label (P.original h)) (B.rank h)
  basis-flexible h = record
    { value = F.code h
    ; realizes = subst (λ t → S.Realizes S.empty t (F.code h)) (sym (basis-program h))
        (S.closed-atom (Code.classifier h))
    ; sorted = F.code-typed h
    ; classifies = cong tyOf (basis-subject h) ∙ basis-classifies h
    }

  basis-certificate : (h : B.Atom) → CC.ClassifierCertificate (P.label (P.original h))
    (Code.classifier-program (P.label (P.original h)))
  basis-certificate h = pack (P.label (P.original h))
    (subst (Flexible (P.label (P.original h))) (sym (basis-rank h)) (basis-flexible h))

certificate : (h : Code.CatalogueAtom) → CC.ClassifierCertificate h (Code.classifier-program h)
certificate (Code.base (Code.K a b)) = basis-certificate (B.K a b)
certificate (Code.base (Code.P a b)) = basis-certificate (B.P a b)
certificate (Code.base (Code.S a b c)) = basis-certificate (B.S a b c)
certificate (Code.I1 a) = basis-certificate (B.I1 a)
certificate (Code.I6 a b) = basis-certificate (B.I6 a b)
certificate (Code.I7 a b) = basis-certificate (B.I7 a b)
certificate (Code.P3 a b c) = basis-certificate (B.P3 a b c)
certificate (Code.classifier h) = record
  { value = univ (B.rank h)
  ; realizes = S.universe-code (B.rank h)
  ; sorted = refl
  ; classifies = λ i → zero , sym (El-univ (B.rank h)) i
  }
certificate (Code.stage s@(St.full h e)) =
  certify (Code.stage s) (Catalogue.scheme-type s (F.canonical h)) refl
    (A.catalogue-closed (Code.stage (St.classifier-code s)))
    (S.closed-atom (Code.stage (St.classifier-code s))) (scheme-encoding s)
certificate (Code.stage s@(St.sort-tail h k e d)) =
  certify (Code.stage s) (Catalogue.scheme-type s (F.canonical h)) refl
    (A.catalogue-closed (Code.stage (St.classifier-code s)))
    (S.closed-atom (Code.stage (St.classifier-code s))) (scheme-encoding s)
certificate (Code.stage s@(St.domain-prefix h j e)) =
  certify (Code.stage s) (Catalogue.scheme-type s (F.canonical h)) refl
    (A.catalogue-closed (Code.stage (St.classifier-code s)))
    (S.closed-atom (Code.stage (St.classifier-code s))) (scheme-encoding s)

import CombinatoryRealizationNaturality as Natural

-- The compiler's closed annotation leaf reindexes into any represented
-- source context. All guards and the decoding path are derived from the
-- concrete closed certificate above.
module InContext {n : Nat} (Ω : S.Context n) (h : Code.CatalogueAtom) where
  private
    cert = certificate h
    r = Code.catalogue-rank h
    closed-value : Tm empty
    closed-value = CC.ClassifierCertificate.value cert
    closed-sort : tyOf closed-value ≡ (zero , U r)
    closed-sort = CC.ClassifierCertificate.sorted cert

  value : Tm (S.world Ω)
  value = subTm closed-value eps

  realizes : S.Realizes Ω (S.rename (λ ()) (Code.classifier-program h)) value
  realizes = Natural.Catalogue.closed-realizes Ω (CC.ClassifierCertificate.realizes cert)

  sorted : tyOf value ≡ (zero , U r)
  sorted = El-sub-guard r closed-value closed-sort (eps {Γ = S.world Ω})

  classifies : tyOf (subTm (A.catalogue-closed h) (eps {Γ = S.world Ω}))
    ≡ (r , El r value sorted)
  classifies = cong (λ X → subRanked X (eps {Γ = S.world Ω}))
    (CC.ClassifierCertificate.classifies cert)
    ∙ λ i → r , El-sub r closed-value closed-sort (eps {Γ = S.world Ω}) sorted i
