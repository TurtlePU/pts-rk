{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixRecovery where

-- Recover an actual typed source tuple from any realization of the literal
-- prefix program. Only the smaller function prefix is inverted recursively;
-- its domain metadata is supplied by the existing forward theorem.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (just)
open import Cubical.Data.Maybe.Properties using (just-inj)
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
import CombinatoryPrefixRealization as Forward
import CombinatoryPrefixRealizationStep as Syntax
import CombinatoryRealizationInputs as Inputs
import CombinatoryRealizationUnique as Unique
import CombinatoryTupleAppend as Append
open import CombinatoryTupleAppendValues using (values-extend)
open import CombinatoryLogical using (El-cong)
private module S = A.CatalogueSource

Recovered : ∀ {n} (Ω : S.Context n) → P.Arguments n → Q.Package C.empty → Set
Recovered Ω xs package = Σ (C.Sub (S.world Ω) (Q.context package))
  (λ σ → V.Tuple Ω (Q.telescope package) σ xs)

module Step {n : Nat} (Ω : S.Context n)
  (h : P.Head) (xs : P.Arguments n) (x : P.Code n)
  (j : Fin (P.arity (P.classifier h)))
  (position : P.position (P.arity (P.classifier h)) (P.length xs) ≡ just j)
  (count : St.index j ≡ P.length xs)
  (IH : (g : P.Head) (package : Q.Package C.empty)
    → Q.at (P.classifier g) (P.length xs) ≡ just package
    → {v : C.Tm (S.world Ω)} → S.Realizes Ω (P.annotated g xs) v
    → Recovered Ω xs package) where

  private
    c = P.classifier h
    module F = Frame.Frame c j
    Dhead = P.domain c j
    Ehead = P.family c j
    D = P.annotated Dhead xs
    E = P.annotated Ehead xs
    f = P.annotated h xs
    atD : Q.at (P.classifier Dhead) (P.length xs) ≡ just F.domain-package
    atD = cong (Q.at (P.classifier Dhead)) (sym count) ∙ Frame.domain-at c j
    atE : Q.at (P.classifier Ehead) (P.length xs) ≡ just F.family-package
    atE = cong (Q.at (P.classifier Ehead)) (sym count) ∙ Frame.family-at c j
    atF : Q.at c (P.length xs) ≡ just F.current-package
    atF = cong (Q.at c) (sym count) ∙ Frame.current-at c j
    okD = Pure.annotate-exact Dhead xs (Pos.bound (P.classifier Dhead) (P.length xs) F.domain-package atD)
    okE = Pure.annotate-exact Ehead xs (Pos.bound (P.classifier Ehead) (P.length xs) F.family-package atE)
    okF = Pure.annotate-exact h xs (Pos.bound c (P.length xs) F.current-package atF)
    module Parsed = Syntax.Step Ω h xs x j position D E f okD okE okF

  module Supplied {v : C.Tm (S.world Ω)}
    (r : S.Realizes Ω (P.annotated h (P.snoc xs x)) v) where
    private
      parsed : Inputs.Application Ω F.a F.b D E f x v
      parsed = Inputs.inputs Ω (subst (λ code → S.Realizes Ω code v) Parsed.syntax-path r)
      module I = Inputs.Application parsed
      prior : Recovered Ω xs F.current-package
      prior = IH h F.current-package atF I.function-realized
      σ : C.Sub (S.world Ω) (C.Catalogue.end F.Domains)
      σ = fst prior
      rd : R.Realization Ω Dhead xs F.domain-package σ
      rd = Forward.realize Ω xs Dhead F.domain-package atD σ (snd prior)
      canonical-domain : C.Tm (S.world Ω)
      canonical-domain = C.Catalogue.runTuple F.Domains σ
        (C.subTm (H.subject Dhead) (C.eps {Γ = S.world Ω})) (R.sequence rd)
      pd : C.tyOf canonical-domain ≡ (zero , C.U F.a)
      pd = R.sorted rd ∙ λ i → zero , C.U-sub F.a σ i
      same-domain : I.domain ≡ canonical-domain
      same-domain = Unique.Catalogue.unique I.domain-realized (R.realized rd)
      domain-path : C.El F.a I.domain I.domain-typed ≡ C.subTy F.Domain σ
      domain-path = El-cong F.a same-domain I.domain-typed pd
        ∙ Frame.domain-decoder c j σ (R.sequence rd) pd
      px : C.tyOf I.argument ≡ (F.a , C.subTy F.Domain σ)
      px = I.argument-typed ∙ λ i → F.a , domain-path i
      σ′ : C.Sub (S.world Ω) (Q.context F.next-package)
      σ′ = Append.extend-sub F.Domains F.Domain σ I.argument px
      values : V.Tuple Ω (Q.telescope F.next-package) σ′ (P.snoc xs x)
      values = subst (V.Realizes Ω (P.snoc xs x))
        (sym (values-extend F.Domains F.Domain σ I.argument px))
        (V.snoc-values (snd prior) I.argument-realized)

    recovered : Recovered Ω (P.snoc xs x) F.next-package
    recovered = σ′ , values

  recover : {v : C.Tm (S.world Ω)} → S.Realizes Ω (P.annotated h (P.snoc xs x)) v
    → Recovered Ω (P.snoc xs x) F.next-package
  recover r = Supplied.recovered r

recover : ∀ {n} (Ω : S.Context n) (xs : P.Arguments n)
  (h : P.Head) (package : Q.Package C.empty)
  → Q.at (P.classifier h) (P.length xs) ≡ just package
  → {v : C.Tm (S.world Ω)} → S.Realizes Ω (P.annotated h xs) v
  → Recovered Ω xs package
recover Ω P.empty h package at r = subst (Recovered Ω P.empty)
  (just-inj _ _ (sym (R.zero-at (P.classifier h)) ∙ at))
  (C.eps {Γ = S.world Ω} , V.empty-values)
recover Ω (P.snoc xs x) h package at r =
  let c = P.classifier h
      found = Pos.next c (P.length xs) package at
      j = fst found
      position = fst (snd found)
      count = fst (snd (snd found))
      package-path : Frame.Frame.next-package c j ≡ package
      package-path = just-inj _ _ (sym (Frame.next-at c j)
        ∙ cong (Q.at c) (cong suc count) ∙ at)
  in subst (Recovered Ω (P.snoc xs x)) package-path
    (Step.recover Ω h xs x j position count (recover Ω xs) r)

-- The recovered tuple gives the original fixed classifier and an actual
-- application sequence for the supplied value, not merely a new inhabitant.
module _ {n : Nat} (Ω : S.Context n) (h : P.Head) (xs : P.Arguments n)
  (package : Q.Package C.empty) (v : C.Tm (S.world Ω)) where
  record Exact : Set where
    field
      substitution : C.Sub (S.world Ω) (Q.context package)
      arguments : V.Tuple Ω (Q.telescope package) substitution xs
      sequence : C.Catalogue.TupleSpine (Q.telescope package) substitution
        (C.subTm (H.subject h) (C.eps {Γ = S.world Ω}))
      value-path : C.Catalogue.runTuple (Q.telescope package) substitution
        (C.subTm (H.subject h) (C.eps {Γ = S.world Ω})) sequence ≡ v
      sorted : C.tyOf v ≡ (Q.rank package , C.subTy (Q.tail package) substitution)
  open Exact public

  exact : Q.at (P.classifier h) (P.length xs) ≡ just package
    → S.Realizes Ω (P.annotated h xs) v → Exact
  exact at rv =
    let recovered = recover Ω xs h package at rv
        σ = fst recovered
        ds = snd recovered
        realized = Forward.realize Ω xs h package at σ ds
        p = Unique.Catalogue.unique (R.realized realized) rv
    in record
      { substitution = σ ; arguments = ds ; sequence = R.sequence realized
      ; value-path = p ; sorted = sym (cong C.tyOf p) ∙ R.sorted realized }
