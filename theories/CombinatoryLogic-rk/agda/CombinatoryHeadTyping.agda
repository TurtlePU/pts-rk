{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHeadTyping where

-- Literal source typing of the same fixed heads and classifier descriptors
-- used by the data-only output reannotator. No requested bracket is a premise.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import StrongCombinatory hiding (done; step)
import CatalogueBasis as Basis
import SCanonical as SC
import SGuardIrrelevance as SG
import CatalogueStages as St
import CombinatoryPrefixReannotation as P
import CombinatoryClassifiers as F
import AnnotatedCombinatorySource as A
open import CombinatoryCatalogueApplication using (basis-subject; basis-sorted; apply-prefix)
open import CombinatoryCatalogueClosure using (cutType; cut-compose; domain-cut)
open Catalogue using (Telescope; end; prefix; fold; TupleSpine; runTuple)

private variable Γ : Con

owner : P.Classifier → Basis.Atom
owner (P.original-type h) = h
owner (P.prefix-sort h k d) = h

telescope : (c : P.Classifier) → Telescope empty (P.ranks c)
telescope (P.original-type h) = Catalogue.fixed h (F.canonical h)
telescope (P.prefix-sort h k d) = prefix (Catalogue.fixed h (F.canonical h)) k

tail : (c : P.Classifier) → Ty (end (telescope c)) (P.tail-rank c)
tail (P.original-type h) = Catalogue.tail h (F.canonical h)
tail (P.prefix-sort h k d) = U d

classified : P.Classifier → RankedTy empty
classified c = St.product-rank (P.ranks c) (P.tail-rank c) , fold (telescope c) (tail c)

subject : P.Head → Tm empty
subject h = A.catalogue-closed (P.label h)

private
  original-agrees : (h : Basis.Atom)
    → subject (P.original h) ≡ basis-subject h (F.canonical h)
  original-agrees (Basis.K a b) = refl
  original-agrees (Basis.P a b) = refl
  original-agrees (Basis.S a b c) = SG.S-guard-independent a b c
    (SC.Canonical.canonical a b c) (F.canonical (Basis.S a b c))
  original-agrees (Basis.I1 a) = refl
  original-agrees (Basis.I6 a b) = refl
  original-agrees (Basis.I7 a b) = refl
  original-agrees (Basis.P3 a b c) = refl

head-typed : (h : P.Head) → tyOf (subject h) ≡ classified (P.classifier h)
head-typed (P.original h) = cong tyOf (original-agrees h)
  ∙ basis-sorted h (F.canonical h) ∙ sym (Catalogue.fixed-classifier h (F.canonical h))
head-typed (P.scheme (St.full h e)) = refl
head-typed (P.scheme (St.sort-tail h k e d)) = cut-compose (Catalogue.fixed h (F.canonical h)) k e
  (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e)
head-typed (P.scheme (St.domain-prefix h j e)) = domain-cut (Catalogue.fixed h (F.canonical h)) j e
  (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j)
    (St.domain-rank (St.domain-ranks h) j) e)

-- The head and every proper prefix now have actual source applications.
head-prefix : (h : P.Head) (e : Fin (suc (P.arity (P.classifier h))))
  (σ : Sub Γ (end (prefix (telescope (P.classifier h)) e)))
  → Σ (TupleSpine (prefix (telescope (P.classifier h)) e) σ (subTm (subject h) eps))
      (λ ds → tyOf (runTuple (prefix (telescope (P.classifier h)) e) σ (subTm (subject h) eps) ds)
        ≡ (St.suffix-rank (P.ranks (P.classifier h)) (P.tail-rank (P.classifier h)) e ,
          subTy (Catalogue.remaining (telescope (P.classifier h)) (tail (P.classifier h)) e) σ))
head-prefix h e σ = apply-prefix (telescope (P.classifier h)) (tail (P.classifier h)) e σ
  (subject h) (head-typed h)
