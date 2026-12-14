{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataPackages where

-- Literal package agreement for the three recursive output-annotation
-- calls. Finite bounded cases identify the exact source telescope and tail
-- together; no product injectivity or native equality is used.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Foundations.Prelude using (substRefl)
open import Cubical.Data.Maybe using (just)
import CatalogueBasis as B
import CatalogueStages as St
import StrongCombinatory as C
import CombinatoryClassifiers as F
import CombinatoryPrefixReannotation as P
import CombinatoryPrefixMetadata as Original
import CombinatorySchemeMetadata as Scheme
import CombinatoryTypedPackages as Package
import CombinatoryAppendPackage as Append
open import CombinatoryCatalogueSplit using (after-domain)
open C.Catalogue using (end; fixed; tail)

domain-package : (c : P.Classifier) → Fin (P.arity c) → Package.Package C.empty
domain-package (P.original-type h) j = Package.from (Original.Domains h j) (C.U (Original.arity h j))
domain-package (P.prefix-sort h k d) j = Package.from (Scheme.Domains h k j) (C.U (Scheme.arity h k j))

family-package : (c : P.Classifier) → Fin (P.arity c) → Package.Package C.empty
family-package (P.original-type h) j = Package.from (Original.Domains h j)
  (C.Pi (Original.Domain h j) (C.U (Original.result-rank h j)))
family-package (P.prefix-sort h k d) j = Package.from (Scheme.Domains h k j)
  (C.Pi (Scheme.Domain h k j) (C.U (Scheme.result-rank h k j)))

current-package : (c : P.Classifier) → Fin (P.arity c) → Package.Package C.empty
current-package (P.original-type h) j = Package.from (Original.Domains h j)
  (C.Pi (Original.Domain h j) (Original.Result h j))
current-package (P.prefix-sort h k d) j = Package.from (Scheme.Domains h k j)
  (C.Pi (Scheme.Domain h k j) (Scheme.Result h k d j))

appended-package : (c : P.Classifier) → Fin (P.arity c) → Package.Package C.empty
appended-package (P.original-type h) j = Append.appended (Original.Domains h j)
  (Original.Domain h j) (Original.Result h j)
appended-package (P.prefix-sort h k d) j = Append.appended (Scheme.Domains h k j)
  (Scheme.Domain h k j) (Scheme.Result h k d j)

record Agreements (c : P.Classifier) (j : Fin (P.arity c)) : Set where
  constructor agrees
  field
    domain : Package.at (P.classifier (P.domain c j)) (St.index j) ≡ just (domain-package c j)
    family : Package.at (P.classifier (P.family c j)) (St.index j) ≡ just (family-package c j)
    current : Package.at c (St.index j) ≡ just (current-package c j)
    next : Package.at c (suc (St.index j)) ≡ just (appended-package c j)
open Agreements public

original : (h : B.Atom) (j : Fin (St.arity h)) → Agreements (P.original-type h) j
original (B.K a b) j = St.fin-cases (λ q → Agreements (P.original-type (B.K a b)) (q)) j
    (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.K a b) (fzero)) (C.Pi (Original.Domain (B.K a b) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.K a b) (fzero))) (Original.Domain (B.K a b) (fzero)))} (after-domain (fixed (B.K a b) (F.canonical (B.K a b))) (tail (B.K a b) (F.canonical (B.K a b))) (fzero)))))
      (cong (λ X → just (Append.appended (Original.Domains (B.K a b) (fzero)) (Original.Domain (B.K a b) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.K a b) (fzero))) (Original.Domain (B.K a b) (fzero)))} (after-domain (fixed (B.K a b) (F.canonical (B.K a b))) (tail (B.K a b) (F.canonical (B.K a b))) (fzero))))))
    (λ q0 → St.fin-cases (λ q → Agreements (P.original-type (B.K a b)) (fsuc (q))) q0
        (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.K a b) (fsuc (fzero))) (C.Pi (Original.Domain (B.K a b) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.K a b) (fsuc (fzero)))) (Original.Domain (B.K a b) (fsuc (fzero))))} (after-domain (fixed (B.K a b) (F.canonical (B.K a b))) (tail (B.K a b) (F.canonical (B.K a b))) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.K a b) (fsuc (fzero))) (Original.Domain (B.K a b) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.K a b) (fsuc (fzero)))) (Original.Domain (B.K a b) (fsuc (fzero))))} (after-domain (fixed (B.K a b) (F.canonical (B.K a b))) (tail (B.K a b) (F.canonical (B.K a b))) (fsuc (fzero)))))))
        (λ q1 → St.fin-cases (λ q → Agreements (P.original-type (B.K a b)) (fsuc (fsuc (q)))) q1
            (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.K a b) (fsuc (fsuc (fzero)))) (C.Pi (Original.Domain (B.K a b) (fsuc (fsuc (fzero)))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.K a b) (fsuc (fsuc (fzero))))) (Original.Domain (B.K a b) (fsuc (fsuc (fzero)))))} (after-domain (fixed (B.K a b) (F.canonical (B.K a b))) (tail (B.K a b) (F.canonical (B.K a b))) (fsuc (fsuc (fzero)))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.K a b) (fsuc (fsuc (fzero)))) (Original.Domain (B.K a b) (fsuc (fsuc (fzero)))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.K a b) (fsuc (fsuc (fzero))))) (Original.Domain (B.K a b) (fsuc (fsuc (fzero)))))} (after-domain (fixed (B.K a b) (F.canonical (B.K a b))) (tail (B.K a b) (F.canonical (B.K a b))) (fsuc (fsuc (fzero))))))))
            (λ q2 → St.fin-cases (λ q → Agreements (P.original-type (B.K a b)) (fsuc (fsuc (fsuc (q))))) q2
                (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (C.Pi (Original.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))))) (Original.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (fixed (B.K a b) (F.canonical (B.K a b))) (tail (B.K a b) (F.canonical (B.K a b))) (fsuc (fsuc (fsuc (fzero))))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (Original.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))))) (Original.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (fixed (B.K a b) (F.canonical (B.K a b))) (tail (B.K a b) (F.canonical (B.K a b))) (fsuc (fsuc (fsuc (fzero)))))))))
                (λ ()))))
original (B.P a b) j = St.fin-cases (λ q → Agreements (P.original-type (B.P a b)) (q)) j
    (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.P a b) (fzero)) (C.Pi (Original.Domain (B.P a b) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.P a b) (fzero))) (Original.Domain (B.P a b) (fzero)))} (after-domain (fixed (B.P a b) (F.canonical (B.P a b))) (tail (B.P a b) (F.canonical (B.P a b))) (fzero)))))
      (cong (λ X → just (Append.appended (Original.Domains (B.P a b) (fzero)) (Original.Domain (B.P a b) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.P a b) (fzero))) (Original.Domain (B.P a b) (fzero)))} (after-domain (fixed (B.P a b) (F.canonical (B.P a b))) (tail (B.P a b) (F.canonical (B.P a b))) (fzero))))))
    (λ q0 → St.fin-cases (λ q → Agreements (P.original-type (B.P a b)) (fsuc (q))) q0
        (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.P a b) (fsuc (fzero))) (C.Pi (Original.Domain (B.P a b) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.P a b) (fsuc (fzero)))) (Original.Domain (B.P a b) (fsuc (fzero))))} (after-domain (fixed (B.P a b) (F.canonical (B.P a b))) (tail (B.P a b) (F.canonical (B.P a b))) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.P a b) (fsuc (fzero))) (Original.Domain (B.P a b) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.P a b) (fsuc (fzero)))) (Original.Domain (B.P a b) (fsuc (fzero))))} (after-domain (fixed (B.P a b) (F.canonical (B.P a b))) (tail (B.P a b) (F.canonical (B.P a b))) (fsuc (fzero)))))))
        (λ ()))
original (B.S a b c) j = St.fin-cases (λ q → Agreements (P.original-type (B.S a b c)) (q)) j
    (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.S a b c) (fzero)) (C.Pi (Original.Domain (B.S a b c) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fzero))) (Original.Domain (B.S a b c) (fzero)))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fzero)))))
      (cong (λ X → just (Append.appended (Original.Domains (B.S a b c) (fzero)) (Original.Domain (B.S a b c) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fzero))) (Original.Domain (B.S a b c) (fzero)))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fzero))))))
    (λ q0 → St.fin-cases (λ q → Agreements (P.original-type (B.S a b c)) (fsuc (q))) q0
        (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.S a b c) (fsuc (fzero))) (C.Pi (Original.Domain (B.S a b c) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fzero)))) (Original.Domain (B.S a b c) (fsuc (fzero))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.S a b c) (fsuc (fzero))) (Original.Domain (B.S a b c) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fzero)))) (Original.Domain (B.S a b c) (fsuc (fzero))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fzero)))))))
        (λ q1 → St.fin-cases (λ q → Agreements (P.original-type (B.S a b c)) (fsuc (fsuc (q)))) q1
            (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.S a b c) (fsuc (fsuc (fzero)))) (C.Pi (Original.Domain (B.S a b c) (fsuc (fsuc (fzero)))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fsuc (fzero))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fzero)))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fzero)))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.S a b c) (fsuc (fsuc (fzero)))) (Original.Domain (B.S a b c) (fsuc (fsuc (fzero)))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fsuc (fzero))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fzero)))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fzero))))))))
            (λ q2 → St.fin-cases (λ q → Agreements (P.original-type (B.S a b c)) (fsuc (fsuc (fsuc (q))))) q2
                (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (C.Pi (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fsuc (fzero))))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fsuc (fzero)))))))))
                (λ q3 → St.fin-cases (λ q → Agreements (P.original-type (B.S a b c)) (fsuc (fsuc (fsuc (fsuc (q)))))) q3
                    (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.Pi (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fsuc (fsuc (fzero)))))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fsuc (fsuc (fzero))))))))))
                    (λ q4 → St.fin-cases (λ q → Agreements (P.original-type (B.S a b c)) (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) q4
                        (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.Pi (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (Original.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))} (after-domain (fixed (B.S a b c) (F.canonical (B.S a b c))) (tail (B.S a b c) (F.canonical (B.S a b c))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))))))
                        (λ ()))))))
original (B.I1 a) j = St.fin-cases (λ q → Agreements (P.original-type (B.I1 a)) (q)) j
    (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.I1 a) (fzero)) (C.Pi (Original.Domain (B.I1 a) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I1 a) (fzero))) (Original.Domain (B.I1 a) (fzero)))} (after-domain (fixed (B.I1 a) (F.canonical (B.I1 a))) (tail (B.I1 a) (F.canonical (B.I1 a))) (fzero)))))
      (cong (λ X → just (Append.appended (Original.Domains (B.I1 a) (fzero)) (Original.Domain (B.I1 a) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I1 a) (fzero))) (Original.Domain (B.I1 a) (fzero)))} (after-domain (fixed (B.I1 a) (F.canonical (B.I1 a))) (tail (B.I1 a) (F.canonical (B.I1 a))) (fzero))))))
    (λ q0 → St.fin-cases (λ q → Agreements (P.original-type (B.I1 a)) (fsuc (q))) q0
        (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.I1 a) (fsuc (fzero))) (C.Pi (Original.Domain (B.I1 a) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I1 a) (fsuc (fzero)))) (Original.Domain (B.I1 a) (fsuc (fzero))))} (after-domain (fixed (B.I1 a) (F.canonical (B.I1 a))) (tail (B.I1 a) (F.canonical (B.I1 a))) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.I1 a) (fsuc (fzero))) (Original.Domain (B.I1 a) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I1 a) (fsuc (fzero)))) (Original.Domain (B.I1 a) (fsuc (fzero))))} (after-domain (fixed (B.I1 a) (F.canonical (B.I1 a))) (tail (B.I1 a) (F.canonical (B.I1 a))) (fsuc (fzero)))))))
        (λ ()))
original (B.I6 a b) j = St.fin-cases (λ q → Agreements (P.original-type (B.I6 a b)) (q)) j
    (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.I6 a b) (fzero)) (C.Pi (Original.Domain (B.I6 a b) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I6 a b) (fzero))) (Original.Domain (B.I6 a b) (fzero)))} (after-domain (fixed (B.I6 a b) (F.canonical (B.I6 a b))) (tail (B.I6 a b) (F.canonical (B.I6 a b))) (fzero)))))
      (cong (λ X → just (Append.appended (Original.Domains (B.I6 a b) (fzero)) (Original.Domain (B.I6 a b) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I6 a b) (fzero))) (Original.Domain (B.I6 a b) (fzero)))} (after-domain (fixed (B.I6 a b) (F.canonical (B.I6 a b))) (tail (B.I6 a b) (F.canonical (B.I6 a b))) (fzero))))))
    (λ ())
original (B.I7 a b) j = St.fin-cases (λ q → Agreements (P.original-type (B.I7 a b)) (q)) j
    (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.I7 a b) (fzero)) (C.Pi (Original.Domain (B.I7 a b) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I7 a b) (fzero))) (Original.Domain (B.I7 a b) (fzero)))} (after-domain (fixed (B.I7 a b) (F.canonical (B.I7 a b))) (tail (B.I7 a b) (F.canonical (B.I7 a b))) (fzero)))))
      (cong (λ X → just (Append.appended (Original.Domains (B.I7 a b) (fzero)) (Original.Domain (B.I7 a b) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I7 a b) (fzero))) (Original.Domain (B.I7 a b) (fzero)))} (after-domain (fixed (B.I7 a b) (F.canonical (B.I7 a b))) (tail (B.I7 a b) (F.canonical (B.I7 a b))) (fzero))))))
    (λ q0 → St.fin-cases (λ q → Agreements (P.original-type (B.I7 a b)) (fsuc (q))) q0
        (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.I7 a b) (fsuc (fzero))) (C.Pi (Original.Domain (B.I7 a b) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I7 a b) (fsuc (fzero)))) (Original.Domain (B.I7 a b) (fsuc (fzero))))} (after-domain (fixed (B.I7 a b) (F.canonical (B.I7 a b))) (tail (B.I7 a b) (F.canonical (B.I7 a b))) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Original.Domains (B.I7 a b) (fsuc (fzero))) (Original.Domain (B.I7 a b) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.I7 a b) (fsuc (fzero)))) (Original.Domain (B.I7 a b) (fsuc (fzero))))} (after-domain (fixed (B.I7 a b) (F.canonical (B.I7 a b))) (tail (B.I7 a b) (F.canonical (B.I7 a b))) (fsuc (fzero)))))))
        (λ ()))
original (B.P3 a b c) j = St.fin-cases (λ q → Agreements (P.original-type (B.P3 a b c)) (q)) j
    (agrees refl refl
      (cong (λ X → just (Package.from (Original.Domains (B.P3 a b c) (fzero)) (C.Pi (Original.Domain (B.P3 a b c) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.P3 a b c) (fzero))) (Original.Domain (B.P3 a b c) (fzero)))} (after-domain (fixed (B.P3 a b c) (F.canonical (B.P3 a b c))) (tail (B.P3 a b c) (F.canonical (B.P3 a b c))) (fzero)))))
      (cong (λ X → just (Append.appended (Original.Domains (B.P3 a b c) (fzero)) (Original.Domain (B.P3 a b c) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Original.Domains (B.P3 a b c) (fzero))) (Original.Domain (B.P3 a b c) (fzero)))} (after-domain (fixed (B.P3 a b c) (F.canonical (B.P3 a b c))) (tail (B.P3 a b c) (F.canonical (B.P3 a b c))) (fzero))))))
    (λ ())

scheme : (h : B.Atom) (k : Fin (suc (St.arity h))) (d : Nat) (j : Fin (St.index k))
  → Agreements (P.prefix-sort h k d) j
scheme (B.K a b) k d = St.fin-cases (λ q → (j : Fin (St.index (q))) → Agreements (P.prefix-sort (B.K a b) (q) d) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → Agreements (P.prefix-sort (B.K a b) (fsuc (q)) d) j) q0
        (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fzero)) d) (q)) j
            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fzero)) (fzero)) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fzero)) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.K a b) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fzero))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fzero)) (fzero)) (Scheme.Domain (B.K a b) (fsuc (fzero)) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.K a b) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fzero))) (C.U d) (fzero))))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (q))) d) j) q1
            (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fzero))) d) (q)) j
                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fsuc (fzero))) (fzero)) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fsuc (fzero))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fzero)))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fsuc (fzero))) (fzero)) (Scheme.Domain (B.K a b) (fsuc (fsuc (fzero))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fzero)))) (C.U d) (fzero))))))
                (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fzero))) d) (fsuc (q))) z0
                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero)))))))
                    (λ ())))
            (λ q2 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (q)))))) → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fsuc (q)))) d) j) q2
                (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fsuc (fzero)))) d) (q)) j
                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero)) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero)) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fzero))))))
                    (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fsuc (fzero)))) d) (fsuc (q))) z0
                        (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero)))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero)))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fsuc (fzero)))))))
                        (λ z1 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fsuc (fzero)))) d) (fsuc (fsuc (q)))) z1
                            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fsuc (fsuc (fzero)))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fsuc (fsuc (fzero))))))))
                            (λ ()))))
                (λ q3 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (q))))))) → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fsuc (fsuc (q))))) d) j) q3
                    (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) d) (q)) j
                        (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fzero))))))
                        (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) d) (fsuc (q))) z0
                            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero)))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero)))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fzero)))))))
                            (λ z1 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) d) (fsuc (fsuc (q)))) z1
                                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fsuc (fzero)))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fsuc (fzero))))))))
                                (λ z2 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) d) (fsuc (fsuc (fsuc (q))))) z2
                                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))) (C.Pi (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fsuc (fsuc (fzero))))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (Scheme.TelescopeOf (B.K a b) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fsuc (fsuc (fzero)))))))))
                                    (λ ())))))
                    (λ ())))))
scheme (B.P a b) k d = St.fin-cases (λ q → (j : Fin (St.index (q))) → Agreements (P.prefix-sort (B.P a b) (q) d) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → Agreements (P.prefix-sort (B.P a b) (fsuc (q)) d) j) q0
        (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.P a b) (fsuc (fzero)) d) (q)) j
            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.P a b) (fsuc (fzero)) (fzero)) (C.Pi (Scheme.Domain (B.P a b) (fsuc (fzero)) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.P a b) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.P a b) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.P a b) (fsuc (fzero))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.P a b) (fsuc (fzero)) (fzero)) (Scheme.Domain (B.P a b) (fsuc (fzero)) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.P a b) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.P a b) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.P a b) (fsuc (fzero))) (C.U d) (fzero))))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → Agreements (P.prefix-sort (B.P a b) (fsuc (fsuc (q))) d) j) q1
            (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.P a b) (fsuc (fsuc (fzero))) d) (q)) j
                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.P a b) (fsuc (fsuc (fzero))) (fzero)) (C.Pi (Scheme.Domain (B.P a b) (fsuc (fsuc (fzero))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.P a b) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.P a b) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.P a b) (fsuc (fsuc (fzero)))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.P a b) (fsuc (fsuc (fzero))) (fzero)) (Scheme.Domain (B.P a b) (fsuc (fsuc (fzero))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.P a b) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.P a b) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.P a b) (fsuc (fsuc (fzero)))) (C.U d) (fzero))))))
                (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.P a b) (fsuc (fsuc (fzero))) d) (fsuc (q))) z0
                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.P a b) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) (Scheme.Domain (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.P a b) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.P a b) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero)))))))
                    (λ ())))
            (λ ())))
scheme (B.S a b c) k d = St.fin-cases (λ q → (j : Fin (St.index (q))) → Agreements (P.prefix-sort (B.S a b c) (q) d) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → Agreements (P.prefix-sort (B.S a b c) (fsuc (q)) d) j) q0
        (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fzero)) d) (q)) j
            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fzero)) (fzero)) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fzero)) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fzero))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fzero)) (fzero)) (Scheme.Domain (B.S a b c) (fsuc (fzero)) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fzero))) (C.U d) (fzero))))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (q))) d) j) q1
            (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fzero))) d) (q)) j
                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fzero))) (fzero)) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fzero))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fzero)))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fzero))) (fzero)) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fzero))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fzero)))) (C.U d) (fzero))))))
                (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fzero))) d) (fsuc (q))) z0
                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero)))))))
                    (λ ())))
            (λ q2 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (q)))))) → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (q)))) d) j) q2
                (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) d) (q)) j
                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero)) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero)) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fzero))))))
                    (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) d) (fsuc (q))) z0
                        (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fsuc (fzero)))))))
                        (λ z1 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) d) (fsuc (fsuc (q)))) z1
                            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fsuc (fsuc (fzero)))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fzero)))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fzero))))) (C.U d) (fsuc (fsuc (fzero))))))))
                            (λ ()))))
                (λ q3 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (q))))))) → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (q))))) d) j) q3
                    (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) d) (q)) j
                        (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fzero))))))
                        (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) d) (fsuc (q))) z0
                            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fzero)))))))
                            (λ z1 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) d) (fsuc (fsuc (q)))) z1
                                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fsuc (fzero)))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fsuc (fzero))))))))
                                (λ z2 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) d) (fsuc (fsuc (fsuc (q))))) z2
                                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fsuc (fsuc (fzero))))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero))))) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.U d) (fsuc (fsuc (fsuc (fzero)))))))))
                                    (λ ())))))
                    (λ q4 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (fsuc (q)))))))) → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (q)))))) d) j) q4
                        (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) d) (q)) j
                            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero)) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero)) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fzero))))))
                            (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) d) (fsuc (q))) z0
                                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fsuc (fzero)))))))
                                (λ z1 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) d) (fsuc (fsuc (q)))) z1
                                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero)))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero)))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fsuc (fsuc (fzero)))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero)))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fsuc (fsuc (fzero))))))))
                                    (λ z2 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) d) (fsuc (fsuc (fsuc (q))))) z2
                                        (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero))))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fsuc (fsuc (fsuc (fzero))))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fsuc (fsuc (fsuc (fzero)))))))))
                                        (λ z3 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) d) (fsuc (fsuc (fsuc (fsuc (q)))))) z3
                                            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fsuc (fsuc (fsuc (fsuc (fzero)))))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.U d) (fsuc (fsuc (fsuc (fsuc (fzero))))))))))
                                            (λ ()))))))
                        (λ q5 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))))) → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) d) j) q5
                            (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) d) (q)) j
                                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero)) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero)) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fzero))))))
                                (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) d) (fsuc (q))) z0
                                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fzero)))))))
                                    (λ z1 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) d) (fsuc (fsuc (q)))) z1
                                        (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero)))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero)))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fsuc (fzero)))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero)))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero)))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fzero)))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fsuc (fzero))))))))
                                        (λ z2 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) d) (fsuc (fsuc (fsuc (q))))) z2
                                            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero))))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fsuc (fsuc (fzero))))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fzero))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fsuc (fsuc (fzero)))))))))
                                            (λ z3 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) d) (fsuc (fsuc (fsuc (fsuc (q)))))) z3
                                                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fsuc (fsuc (fsuc (fzero)))))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fzero)))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fsuc (fsuc (fsuc (fzero))))))))))
                                                (λ z4 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) d) (fsuc (fsuc (fsuc (fsuc (fsuc (q))))))) z4
                                                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (C.Pi (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (Scheme.Domain (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero))))))))} (after-domain (Scheme.TelescopeOf (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))) (C.U d) (fsuc (fsuc (fsuc (fsuc (fsuc (fzero)))))))))))
                                                    (λ ())))))))
                            (λ ())))))))
scheme (B.I1 a) k d = St.fin-cases (λ q → (j : Fin (St.index (q))) → Agreements (P.prefix-sort (B.I1 a) (q) d) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → Agreements (P.prefix-sort (B.I1 a) (fsuc (q)) d) j) q0
        (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.I1 a) (fsuc (fzero)) d) (q)) j
            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.I1 a) (fsuc (fzero)) (fzero)) (C.Pi (Scheme.Domain (B.I1 a) (fsuc (fzero)) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I1 a) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.I1 a) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I1 a) (fsuc (fzero))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.I1 a) (fsuc (fzero)) (fzero)) (Scheme.Domain (B.I1 a) (fsuc (fzero)) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I1 a) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.I1 a) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I1 a) (fsuc (fzero))) (C.U d) (fzero))))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → Agreements (P.prefix-sort (B.I1 a) (fsuc (fsuc (q))) d) j) q1
            (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.I1 a) (fsuc (fsuc (fzero))) d) (q)) j
                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.I1 a) (fsuc (fsuc (fzero))) (fzero)) (C.Pi (Scheme.Domain (B.I1 a) (fsuc (fsuc (fzero))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I1 a) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.I1 a) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I1 a) (fsuc (fsuc (fzero)))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.I1 a) (fsuc (fsuc (fzero))) (fzero)) (Scheme.Domain (B.I1 a) (fsuc (fsuc (fzero))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I1 a) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.I1 a) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I1 a) (fsuc (fsuc (fzero)))) (C.U d) (fzero))))))
                (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.I1 a) (fsuc (fsuc (fzero))) d) (fsuc (q))) z0
                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.I1 a) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero))) (Scheme.Domain (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.I1 a) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.I1 a) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero)))))))
                    (λ ())))
            (λ ())))
scheme (B.I6 a b) k d = St.fin-cases (λ q → (j : Fin (St.index (q))) → Agreements (P.prefix-sort (B.I6 a b) (q) d) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → Agreements (P.prefix-sort (B.I6 a b) (fsuc (q)) d) j) q0
        (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.I6 a b) (fsuc (fzero)) d) (q)) j
            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.I6 a b) (fsuc (fzero)) (fzero)) (C.Pi (Scheme.Domain (B.I6 a b) (fsuc (fzero)) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I6 a b) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.I6 a b) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I6 a b) (fsuc (fzero))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.I6 a b) (fsuc (fzero)) (fzero)) (Scheme.Domain (B.I6 a b) (fsuc (fzero)) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I6 a b) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.I6 a b) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I6 a b) (fsuc (fzero))) (C.U d) (fzero))))))
            (λ ()))
        (λ ()))
scheme (B.I7 a b) k d = St.fin-cases (λ q → (j : Fin (St.index (q))) → Agreements (P.prefix-sort (B.I7 a b) (q) d) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → Agreements (P.prefix-sort (B.I7 a b) (fsuc (q)) d) j) q0
        (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.I7 a b) (fsuc (fzero)) d) (q)) j
            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.I7 a b) (fsuc (fzero)) (fzero)) (C.Pi (Scheme.Domain (B.I7 a b) (fsuc (fzero)) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I7 a b) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.I7 a b) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I7 a b) (fsuc (fzero))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.I7 a b) (fsuc (fzero)) (fzero)) (Scheme.Domain (B.I7 a b) (fsuc (fzero)) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I7 a b) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.I7 a b) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I7 a b) (fsuc (fzero))) (C.U d) (fzero))))))
            (λ ()))
        (λ q1 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (fsuc (q))))) → Agreements (P.prefix-sort (B.I7 a b) (fsuc (fsuc (q))) d) j) q1
            (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.I7 a b) (fsuc (fsuc (fzero))) d) (q)) j
                (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fzero)) (C.Pi (Scheme.Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I7 a b) (fsuc (fsuc (fzero)))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fzero)) (Scheme.Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fzero))) (Scheme.Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fzero)))} (after-domain (Scheme.TelescopeOf (B.I7 a b) (fsuc (fsuc (fzero)))) (C.U d) (fzero))))))
                (λ z0 → St.fin-cases (λ q → Agreements (P.prefix-sort (B.I7 a b) (fsuc (fsuc (fzero))) d) (fsuc (q))) z0
                    (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) (C.Pi (Scheme.Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.I7 a b) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero))))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) (Scheme.Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero))) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero)))) (Scheme.Domain (B.I7 a b) (fsuc (fsuc (fzero))) (fsuc (fzero))))} (after-domain (Scheme.TelescopeOf (B.I7 a b) (fsuc (fsuc (fzero)))) (C.U d) (fsuc (fzero)))))))
                    (λ ())))
            (λ ())))
scheme (B.P3 a b c) k d = St.fin-cases (λ q → (j : Fin (St.index (q))) → Agreements (P.prefix-sort (B.P3 a b c) (q) d) j) k
    (λ ())
    (λ q0 → St.fin-cases (λ q → (j : Fin (St.index (fsuc (q)))) → Agreements (P.prefix-sort (B.P3 a b c) (fsuc (q)) d) j) q0
        (λ j → St.fin-cases (λ q → Agreements (P.prefix-sort (B.P3 a b c) (fsuc (fzero)) d) (q)) j
            (agrees refl refl
      (cong (λ X → just (Package.from (Scheme.Domains (B.P3 a b c) (fsuc (fzero)) (fzero)) (C.Pi (Scheme.Domain (B.P3 a b c) (fsuc (fzero)) (fzero)) X))) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.P3 a b c) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.P3 a b c) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.P3 a b c) (fsuc (fzero))) (C.U d) (fzero)))))
      (cong (λ X → just (Append.appended (Scheme.Domains (B.P3 a b c) (fsuc (fzero)) (fzero)) (Scheme.Domain (B.P3 a b c) (fsuc (fzero)) (fzero)) X)) (sym (substRefl {B = C.Ty (C.ext (end (Scheme.Domains (B.P3 a b c) (fsuc (fzero)) (fzero))) (Scheme.Domain (B.P3 a b c) (fsuc (fzero)) (fzero)))} (after-domain (Scheme.TelescopeOf (B.P3 a b c) (fsuc (fzero))) (C.U d) (fzero))))))
            (λ ()))
        (λ ()))

all : (c : P.Classifier) (j : Fin (P.arity c)) → Agreements c j
all (P.original-type h) j = original h j
all (P.prefix-sort h k d) j = scheme h k d j
