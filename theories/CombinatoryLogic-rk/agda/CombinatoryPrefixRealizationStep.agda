{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixRealizationStep where

-- The actual recursive SNOC clause of the pure prefix annotator has a
-- source realization from its three smaller realized prefixes and ordinary
-- metadata typing guards. This applies equally to original and scheme heads.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
open import Cubical.Data.Maybe using (just)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryPrefixReannotation as P
import CatalogueStages as St
open import CombinatoryLogical using (productFamily)
open import CombinatoryRealizationTransport using (retarget-realized-application)
private module T = A.Syntax A.CatalogueAtom

module Step {n : Nat} (Ω : A.CatalogueSource.Context n)
  (h : P.Head) (xs : P.Arguments n) (x : T.Code n)
  (j : Fin (P.arity (P.classifier h)))
  (at : P.position (P.arity (P.classifier h)) (P.length xs) ≡ just j)
  (D E f : T.Code n)
  (okD : P.annotate (P.domain (P.classifier h) j) xs ≡ just D)
  (okE : P.annotate (P.family (P.classifier h) j) xs ≡ just E)
  (okF : P.annotate h xs ≡ just f) where

  a b : Nat
  a = St.domain-rank (P.ranks (P.classifier h)) j
  b = St.suffix-rank (P.ranks (P.classifier h)) (P.tail-rank (P.classifier h)) (fsuc j)

  syntax-path : P.annotated h (P.snoc xs x) ≡ T.application a b D E f x
  syntax-path = cong (P.extract (T.atom (P.label h)))
    (cong (λ q → P.choose q (λ k → P.join
      (St.domain-rank (P.ranks (P.classifier h)) k)
      (St.suffix-rank (P.ranks (P.classifier h)) (P.tail-rank (P.classifier h)) (fsuc k))
      (P.annotate (P.domain (P.classifier h) k) xs)
      (P.annotate (P.family (P.classifier h) k) xs) (P.annotate h xs) x)) at
    ∙ cong (λ q → P.join a b q (P.annotate (P.family (P.classifier h) j) xs) (P.annotate h xs) x) okD
    ∙ cong (λ q → P.join a b (just D) q (P.annotate h xs) x) okE
    ∙ cong (λ q → P.join a b (just D) (just E) q x) okF)

  module Typed (D′ E′ f′ x′ : C.Tm (A.CatalogueSource.world Ω))
    (rd : A.CatalogueSource.Realizes Ω D D′)
    (re : A.CatalogueSource.Realizes Ω E E′)
    (rf : A.CatalogueSource.Realizes Ω f f′)
    (rx : A.CatalogueSource.Realizes Ω x x′)
    (pD : C.tyOf D′ ≡ (zero , C.U a))
    (pE : C.tyOf E′ ≡ (suc a , C.Pi (C.El a D′ pD) (C.U b)))
    (pF : C.tyOf f′ ≡ (max (suc a) b , C.Pi (C.El a D′ pD)
      (productFamily a b (D′ , pD) (E′ , pE))))
    (px : C.tyOf x′ ≡ (a , C.El a D′ pD)) where

    application : C.Ap f′ x′
    application = C.makeAp (C.El a D′ pD) (productFamily a b (D′ , pD) (E′ , pE)) pF px

    realizes : A.CatalogueSource.Realizes Ω (P.annotated h (P.snoc xs x)) (C.runAp application)
    realizes = subst (λ t → A.CatalogueSource.Realizes Ω t (C.runAp application))
      (sym syntax-path) (A.CatalogueSource.application-code a b rd re rf rx pD pE pF px)

    realizes-at-result : (e : C.Ap f′ x′) → C.apTy application ≡ C.apTy e
      → A.CatalogueSource.Realizes Ω (P.annotated h (P.snoc xs x)) (C.runAp e)
    realizes-at-result e p = retarget-realized-application Ω
      (P.annotated h (P.snoc xs x)) application e realizes p
