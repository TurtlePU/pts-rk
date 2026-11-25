{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryStrongRepresentation where

-- The ordinary source compiler's actual four-child realization supplies the
-- intrinsic literal-image witness. No external beta law qualifies the image.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit.Base using (tt)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryAnnotatedCode as Code
import CombinatoryClassifiers as Classifiers
import CombinatoryLogical as L
import CombinatoryBracketCorrectness as Bracket
import CombinatoryLiteralPatternCompiler as Pattern
import SCanonical as SC
import SGuardIrrelevance as SG
import CatalogueStages as Stages
private module S = A.CatalogueSource

guard : (h : Code.CatalogueAtom) → C.AtomGuard h
guard (Code.base (Code.K a b)) = tt
guard (Code.base (Code.P a b)) = tt
guard (Code.base (Code.S a b c)) = SC.Canonical.canonical a b c
guard (Code.classifier h) = Classifiers.canonical h
guard (Code.stage s) = Classifiers.canonical (C.Catalogue.head s)
guard (Code.I1 a) = tt
guard (Code.I6 a b) = tt
guard (Code.I7 a b) = tt
guard (Code.P3 a b c) = tt

head : (h : Code.CatalogueAtom) → C.atomTerm h (guard h) ≡ A.catalogue-closed h
head (Code.base (Code.K a b)) = refl
head (Code.base (Code.P a b)) = refl
head (Code.base (Code.S a b c)) = SG.S-guard-independent a b c
  (guard (Code.base (Code.S a b c))) (SC.Canonical.canonical a b c)
head (Code.classifier h) = refl
head (Code.stage s) = refl
head (Code.I1 a) = refl
head (Code.I6 a b) = refl
head (Code.I7 a b) = refl
head (Code.P3 a b c) = refl

represent : ∀ {n} {Γ : S.Context n} {t : S.Code n} {v : C.Tm (S.world Γ)}
  → S.Realizes Γ t v → C.Rep (S.environment Γ) t v
represent (S.universe-code i) = C.rep-universe i
represent {Γ = Γ} (S.atom-code h) = subst (C.Rep (S.environment Γ) (S.atom h))
  (cong (λ t → C.subTm t C.eps) (head h)) (C.rep-atom h (guard h))
represent (S.variable-code i) = C.rep-variable i
represent (S.application-code a b {A′ = D} {B′ = E} rd re rf rx pd pe pf px) =
  C.rep-application a b (represent rd) (represent re) (represent rf) (represent rx)
    pd pe (L.PInstance.dBx a b D E pd pe) (L.PInstance.family-type a b D E pd pe)
    pf (px ∙ λ i → a , sym (C.ty-id (C.El a D pd)) i)

environment-extension : ∀ {n} (Γ : S.Context n) (a : Nat) (D : S.Code n)
  (v : C.Tm (S.world Γ)) (rd : S.Realizes Γ D v)
  (pd : C.tyOf v ≡ (zero , C.U a))
  → S.environment (S.extend Γ a D v rd pd) ≡ C.extendEnv (S.environment Γ) (C.El a v pd)
environment-extension Γ a D v rd pd = funExt (λ i → Stages.fin-cases
  (λ i → S.environment (S.extend Γ a D v rd pd) i
    ≡ C.extendEnv (S.environment Γ) (C.El a v pd) i) i refl (λ j → refl))

module InContext {n : Nat} (Ω : S.Context n) (a : Nat)
  (D : S.Code n) (D′ : C.Tm (S.world Ω)) (rd : S.Realizes Ω D D′)
  (pd : C.tyOf D′ ≡ (zero , C.U a)) where
  module Compile = Bracket.InContext Ω a D D′ rd pd
  open Compile using (domain; extended; program)

  literal : {t : S.Code (suc n)} {body : C.Tm (C.ext (S.world Ω) domain)}
    (rt : S.Realizes extended t body)
    → C.LiteralImage domain (Compile.Result.value (Compile.compile rt)) body
  literal {t} {body} rt = C.literal-image (S.environment Ω) D (program t) t D′
    (Compile.Result.value result) body (represent rd) pd refl
    (represent (Compile.Result.realizes result))
    (subst (λ ν → C.Rep ν t body) (environment-extension Ω a D D′ rd pd) (represent rt))
    (Pattern.compiles Code.classifier-program (S.declaration Ω) a D t)
    (Compile.Result.sorted result)
    where result = Compile.compile rt

  -- Equality of represented open bodies now descends to compiled functions.
  -- The two body trees and their proof histories need not be the same.
  compile-xi : {t u : S.Code (suc n)} {b c : C.Tm (C.ext (S.world Ω) domain)}
    (rt : S.Realizes extended t b) (ru : S.Realizes extended u c)
    → b ≡ c → Compile.Result.value (Compile.compile rt) ≡ Compile.Result.value (Compile.compile ru)
  compile-xi rt ru e = C.image-xi (literal rt) (literal ru) e
