{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixInductionStep where

-- The recursive clause uses precisely three smaller independently realized
-- prefixes and the supplied final argument. All metadata and output typing
-- are constructed from the fixed finite source catalogue.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (just)
import StrongCombinatory as C
import CatalogueStages as St
import AnnotatedCombinatorySource as A
import CombinatoryPrefixReannotation as P
import CombinatoryPrefixReannotationProofs as Pure
import CombinatoryHeadTyping as H
import CombinatoryTypedPackages as Q
import CombinatoryPackagePositions as Pos
import CombinatoryArgumentRealization as V
import CombinatoryRealizedSpine as R
import CombinatoryPrefixFrame as Frame
import CombinatoryGivenPrefixMetadata as Given
import CombinatoryTupleSplit as Split
import CombinatoryAppendSpine as Append
open import CombinatoryAppendRealization using (append-realized)
import CombinatoryPrefixRealizationStep as Syntax
open import CombinatoryPiAlong using (argument-along)

private
  module Code = A.Syntax A.CatalogueAtom

  prior-code : ∀ {n} → P.Arguments n → P.Arguments n
  prior-code P.empty = P.empty
  prior-code (P.snoc xs x) = xs
  final-code : ∀ {n} → P.Arguments n → P.Code n
  final-code P.empty = Code.universe zero
  final-code (P.snoc xs x) = x
  prior-value : ∀ {Γ} → V.Values Γ → V.Values Γ
  prior-value V.empty = V.empty
  prior-value (V.snoc vs v) = vs
  final-value : ∀ {Γ} → V.Values Γ → C.Tm Γ
  final-value V.empty = C.univ zero
  final-value (V.snoc vs v) = v

  prior : ∀ {n} {Ω : A.CatalogueSource.Context n}
    {xs : P.Arguments n} {vs : V.Values (A.CatalogueSource.world Ω)}
    → V.Realizes Ω xs vs → V.Realizes Ω (prior-code xs) (prior-value vs)
  prior V.empty-values = V.empty-values
  prior (V.snoc-values ds d) = ds
  final : ∀ {n} {Ω : A.CatalogueSource.Context n}
    {xs : P.Arguments n} {vs : V.Values (A.CatalogueSource.world Ω)}
    → V.Realizes Ω xs vs → A.CatalogueSource.Realizes Ω (final-code xs) (final-value vs)
  final V.empty-values = A.CatalogueSource.universe-code zero
  final (V.snoc-values ds d) = d

  concatenate : (X : Set) {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  concatenate X p q = p ∙ q


module Step {n : Nat} (Ω : A.CatalogueSource.Context n)
  (h : P.Head) (xs : P.Arguments n) (x : P.Code n)
  (j : Fin (P.arity (P.classifier h)))
  (position : P.position (P.arity (P.classifier h)) (P.length xs) ≡ just j)
  (count : St.index j ≡ P.length xs)
  (IH : (g : P.Head) (package : Q.Package C.empty)
    → Q.at (P.classifier g) (P.length xs) ≡ just package → R.At Ω g xs package) where

  private
    c : P.Classifier
    c = P.classifier h
    module F = Frame.Frame c j
    Dhead Ehead : P.Head
    Dhead = P.domain c j
    Ehead = P.family c j
    D E f : P.Code n
    D = P.annotated Dhead xs
    E = P.annotated Ehead xs
    f = P.annotated h xs
    atD : Q.at (P.classifier Dhead) (P.length xs) ≡ just F.domain-package
    atD = cong (Q.at (P.classifier Dhead)) (sym count) ∙ Frame.domain-at c j
    atE : Q.at (P.classifier Ehead) (P.length xs) ≡ just F.family-package
    atE = cong (Q.at (P.classifier Ehead)) (sym count) ∙ Frame.family-at c j
    atF : Q.at c (P.length xs) ≡ just F.current-package
    atF = cong (Q.at c) (sym count) ∙ Frame.current-at c j
    okD : P.annotate Dhead xs ≡ just D
    okD = Pure.annotate-exact Dhead xs (Pos.bound (P.classifier Dhead) (P.length xs) F.domain-package atD)
    okE : P.annotate Ehead xs ≡ just E
    okE = Pure.annotate-exact Ehead xs (Pos.bound (P.classifier Ehead) (P.length xs) F.family-package atE)
    okF : P.annotate h xs ≡ just f
    okF = Pure.annotate-exact h xs (Pos.bound c (P.length xs) F.current-package atF)
    module Parsed = Syntax.Step Ω h xs x j position D E f okD okE okF

  module Supplied (σ : C.Sub (A.CatalogueSource.world Ω) (Q.context F.next-package))
    (args : V.Tuple Ω (Q.telescope F.next-package) σ (P.snoc xs x)) where
    private
      σ₀ : C.Sub (A.CatalogueSource.world Ω) (C.Catalogue.end F.Domains)
      σ₀ = Split.before F.Domains F.Domain σ
      v : C.Tm (A.CatalogueSource.world Ω)
      v = Split.last F.Domains F.Domain σ
      pv : C.tyOf v ≡ (F.a , C.subTy F.Domain σ₀)
      pv = Split.last-typed F.Domains F.Domain σ
      split : V.Realizes Ω (P.snoc xs x) (V.snoc (V.values F.Domains σ₀) v)
      split = subst (V.Realizes Ω (P.snoc xs x)) (Split.values-split F.Domains F.Domain σ) args
      rd : R.Realization Ω Dhead xs F.domain-package σ₀
      rd = IH Dhead F.domain-package atD σ₀ (prior split)
      re : R.Realization Ω Ehead xs F.family-package σ₀
      re = IH Ehead F.family-package atE σ₀ (prior split)
      rf : R.Realization Ω h xs F.current-package σ₀
      rf = IH h F.current-package atF σ₀ (prior split)
      module M = Given.GivenSpines F.Domains F.Domain F.Result
        (H.subject Dhead) (H.subject Ehead) (H.subject h)
        (Frame.domain-decoder c j) (Frame.family-decoder c j)
        {Γ = A.CatalogueSource.world Ω} σ₀ (R.sequence rd) (R.sequence re) (R.sequence rf)
        (R.sorted rd) (R.sorted re) (R.sorted rf)
      guard : C.tyOf v ≡ (F.a , C.El F.a M.D M.pD)
      guard = pv ∙ λ i → F.a , sym M.domain-decoded i
      module Typed = Parsed.Typed M.D M.E M.f v
        (R.realized rd) (R.realized re) (R.realized rf) (final split)
        M.pD M.pE M.pF guard
      back-guard : C.tyOf v ≡ (F.a , C.subTy F.Domain σ₀)
      back-guard = argument-along F.Domain σ₀ (C.El F.a M.D M.pD) (sym M.domain-decoded) v guard
      raw-result : C.apTy Typed.application ≡ (F.b , C.subTy F.Result (C.pair σ₀ v back-guard))
      raw-result = M.result-type v guard
      guard-result : PathP (λ _ → C.RankedTy (A.CatalogueSource.world Ω))
        (F.b , C.subTy F.Result (C.pair σ₀ v back-guard))
        (F.b , C.subTy F.Result (C.pair σ₀ v pv))
      guard-result = λ i → F.b , C.subTy F.Result
        (C.pair σ₀ v (C.rankedSet {Γ = A.CatalogueSource.world Ω} _ _ back-guard pv i))
      tail-result : PathP (λ _ → C.RankedTy (A.CatalogueSource.world Ω))
        (F.b , C.subTy F.Result (C.pair σ₀ v pv))
        (F.b , C.subTy (Q.tail F.next-package) σ)
      tail-result = λ i → F.b , sym (Append.tail-sub F.Domains F.Domain F.Result σ) i
      residual : C.apTy Typed.application ≡ (F.b , C.subTy (Q.tail F.next-package) σ)
      residual = concatenate (C.RankedTy (A.CatalogueSource.world Ω)) raw-result
        (concatenate (C.RankedTy (A.CatalogueSource.world Ω)) guard-result tail-result)

    realized : R.Realization Ω h (P.snoc xs x) F.next-package σ
    realized = append-realized Ω h (P.snoc xs x) F.Domains F.Domain F.Result σ
      (R.sequence rf) Typed.application Typed.realizes residual

  realized : R.At Ω h (P.snoc xs x) F.next-package
  realized σ args = Supplied.realized σ args
