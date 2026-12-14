{-# OPTIONS --cubical --safe --guardedness #-}
module LiftNaturalModel where
open import PTSPrelude
import NominalOperations as N
import NominalModel as Target
import RawNaturalModel as Raw
import NormalizedNaturalModel as M

module Lift (raw : Raw.Model) where
  module R = Raw.Model raw

  classify : {Γ : N.Con} → N.Tm Γ → N.RankedTy Γ
  classify {Γ} t = N.wrapRanked {Γ} (R.tyOf {N.rawCon Γ} (N.rawTm t))
  reindex : {Γ Δ : N.Con} {r : Nat} → N.Ty Δ r → N.Sub Γ Δ → N.Ty Γ r
  reindex {Γ} {Δ} {r} A σ = N.ty {Γ} {r} (R.subTy {N.rawCon Γ} {N.rawCon Δ} {r} (N.rawTy A) (N.rawSub σ))
  U : {Γ : N.Con} → Nat → N.Ty Γ zero
  U {Γ} r = N.ty {Γ} {zero} (R.universe {N.rawCon Γ} r)
  univ : {Γ : N.Con} → Nat → N.Tm Γ
  univ {Γ} r = N.tm {Γ} (R.univ {N.rawCon Γ} r)
  term-sub : {Γ Δ : N.Con} → N.Tm Δ → N.Sub Γ Δ → N.Tm Γ
  term-sub {Γ} {Δ} t σ = N.tm {Γ} (R.subTm {N.rawCon Γ} {N.rawCon Δ} (N.rawTm t) (N.rawSub σ))
  compose : {Γ Δ Θ : N.Con} → N.Sub Δ Θ → N.Sub Γ Δ → N.Sub Γ Θ
  compose {Γ} {Δ} {Θ} σ τ = N.sub {Γ} {Θ} (R.comp {N.rawCon Γ} {N.rawCon Δ} {N.rawCon Θ} (N.rawSub σ) (N.rawSub τ))
  first : {Γ Δ : N.Con} {r : Nat} {A : N.Ty Δ r} → N.Sub Γ (N.ext Δ A) → N.Sub Γ Δ
  first {Γ} {Δ} {r} {A} σ = N.sub {Γ} {Δ} (R.fstS {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ))
  second : {Γ Δ : N.Con} {r : Nat} {A : N.Ty Δ r} → N.Sub Γ (N.ext Δ A) → N.Tm Γ
  second {Γ} {Δ} {r} {A} σ = N.tm {Γ} (R.sndS {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ))
  abstract
    guard : {Γ : N.Con} {r : Nat} {A : N.Ty Γ r} {t : N.Tm Γ}
      → classify {Γ} t ≡ (r , A) → R.tyOf {N.rawCon Γ} (N.rawTm t) ≡ (r , N.rawTy A)
    guard {Γ} p = cong (N.rawRanked {Γ}) p

  univ-type : {Γ : N.Con} (r : Nat) → classify {Γ} (univ {Γ} r) ≡ (zero , U {Γ} zero)
  univ-type {Γ} r = cong (N.wrapRanked {Γ}) (R.univ-type {N.rawCon Γ} r)
  second-type : {Γ Δ : N.Con} {r : Nat} {A : N.Ty Δ r} (σ : N.Sub Γ (N.ext Δ A))
    → classify {Γ} (second {Γ} {Δ} {r} {A} σ) ≡ (r , reindex {Γ} {Δ} {r} A (first {Γ} {Δ} {r} {A} σ))
  second-type {Γ} {Δ} {r} {A} σ = cong (N.wrapRanked {Γ}) (R.sndType {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ))

  model : Target.Model
  model = record
    { tyOf = classify
    ; id = λ {Γ} → N.sub {Γ} {Γ} (R.id {N.rawCon Γ})
    ; comp = compose
    ; eps = λ {Γ} → N.sub {Γ} {N.ε} (R.eps {N.rawCon Γ})
    ; subTy = reindex
    ; subTm = term-sub
    ; fstS = first
    ; sndS = second
    ; pair = λ {Γ} {Δ} {r} {A} σ t p → N.sub {Γ} {N.ext Δ {r} A}
        (R.pair {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ) (N.rawTm t)
          (guard {Γ} {r} {reindex {Γ} {Δ} {r} A σ} {t} p))
    ; universe = U
    ; univ = univ
    ; El = λ {Γ} r t p → N.ty {Γ} {r} (R.El {N.rawCon Γ} r (N.rawTm t)
        (guard {Γ} {zero} {U {Γ} r} {t} p))
    ; Pi = λ {Γ} {a} {b} A B → N.ty {Γ} {max (suc a) b} (R.Pi {N.rawCon Γ} {a} {b} (N.rawTy A) (N.rawTy B))
    ; id-left = λ {Γ} {Δ} σ i → N.sub {Γ} {Δ} (R.id-left {N.rawCon Γ} {N.rawCon Δ} (N.rawSub σ) i)
    ; id-right = λ {Γ} {Δ} σ i → N.sub {Γ} {Δ} (R.id-right {N.rawCon Γ} {N.rawCon Δ} (N.rawSub σ) i)
    ; assoc = λ {Γ} {Δ} {Θ} {Ξ} σ τ ν i → N.sub {Γ} {Ξ}
        (R.assoc {N.rawCon Γ} {N.rawCon Δ} {N.rawCon Θ} {N.rawCon Ξ} (N.rawSub σ) (N.rawSub τ) (N.rawSub ν) i)
    ; eps-unique = λ {Γ} σ i → N.sub {Γ} {N.ε} (R.eps-unique {N.rawCon Γ} (N.rawSub σ) i)
    ; ty-id = λ {Γ} {r} A i → N.ty {Γ} {r} (R.ty-id {N.rawCon Γ} {r} (N.rawTy A) i)
    ; ty-comp = λ {Γ} {Δ} {Θ} {r} A σ τ i → N.ty {Γ} {r}
        (R.ty-comp {N.rawCon Γ} {N.rawCon Δ} {N.rawCon Θ} {r} (N.rawTy A) (N.rawSub σ) (N.rawSub τ) i)
    ; type-sub = λ {Γ} {Δ} t σ → cong (N.wrapRanked {Γ}) (R.type-sub {N.rawCon Γ} {N.rawCon Δ} (N.rawTm t) (N.rawSub σ))
    ; tm-id = λ {Γ} t i → N.tm {Γ} (R.tm-id {N.rawCon Γ} (N.rawTm t) i)
    ; tm-comp = λ {Γ} {Δ} {Θ} t σ τ i → N.tm {Γ}
        (R.tm-comp {N.rawCon Γ} {N.rawCon Δ} {N.rawCon Θ} (N.rawTm t) (N.rawSub σ) (N.rawSub τ) i)
    ; U-sub = λ {Γ} {Δ} σ r i → N.ty {Γ} {zero} (R.U-sub {N.rawCon Γ} {N.rawCon Δ} (N.rawSub σ) r i)
    ; univ-sub = λ {Γ} {Δ} σ r i → N.tm {Γ} (R.univ-sub {N.rawCon Γ} {N.rawCon Δ} (N.rawSub σ) r i)
    ; univ-type = univ-type
    ; sndType = second-type
    ; El-univ = λ {Γ} r → cong (N.ty {Γ} {zero})
        (cong (R.El {N.rawCon Γ} zero (R.univ {N.rawCon Γ} r))
          (M.rankedSet {N.rawCon Γ} _ _
            (guard {Γ} {zero} {U {Γ} zero} {univ {Γ} r} (univ-type {Γ} r))
            (R.univ-type {N.rawCon Γ} r)) ∙ R.El-univ {N.rawCon Γ} r)
    ; El-sub = λ {Γ} {Δ} σ r t p q i → N.ty {Γ} {r}
        (R.El-sub {N.rawCon Γ} {N.rawCon Δ} (N.rawSub σ) r (N.rawTm t)
          (guard {Δ} {zero} {U {Δ} r} {t} p)
          (guard {Γ} {zero} {U {Γ} r} {term-sub {Γ} {Δ} t σ} q) i)
    ; beta-fst = λ {Γ} {Δ} {r} {A} σ t p i → N.sub {Γ} {Δ}
        (R.beta-fst {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ) (N.rawTm t)
          (guard {Γ} {r} {reindex {Γ} {Δ} {r} A σ} {t} p) i)
    ; beta-snd = λ {Γ} {Δ} {r} {A} σ t p i → N.tm {Γ}
        (R.beta-snd {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ) (N.rawTm t)
          (guard {Γ} {r} {reindex {Γ} {Δ} {r} A σ} {t} p) i)
    ; eta-pair = λ {Γ} {Δ} {r} {A} σ → cong (N.sub {Γ} {N.ext Δ {r} A})
        (R.pair-guard-independent {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A}
          (R.fstS {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ))
          (R.sndS {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ))
          (guard {Γ} {r} {reindex {Γ} {Δ} {r} A (first {Γ} {Δ} {r} {A} σ)} {second {Γ} {Δ} {r} {A} σ}
            (second-type {Γ} {Δ} {r} {A} σ))
          (R.sndType {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ))
          ∙ R.eta-pair {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ))
    ; pair-guard-independent = λ {Γ} {Δ} {r} {A} σ t p q i → N.sub {Γ} {N.ext Δ {r} A}
        (R.pair-guard-independent {N.rawCon Γ} {N.rawCon Δ} {r} {N.rawTy A} (N.rawSub σ) (N.rawTm t)
          (guard {Γ} {r} {reindex {Γ} {Δ} {r} A σ} {t} p)
          (guard {Γ} {r} {reindex {Γ} {Δ} {r} A σ} {t} q) i)
    ; pair-comp-with-guard = λ {Γ} {Δ} {Θ} {r} {A} σ t p τ q i → N.sub {Γ} {N.ext Θ {r} A}
        (R.pair-comp-with-guard {N.rawCon Γ} {N.rawCon Δ} {N.rawCon Θ} {r} {N.rawTy A}
          (N.rawSub σ) (N.rawTm t) (guard {Δ} {r} {reindex {Δ} {Θ} {r} A σ} {t} p)
          (N.rawSub τ) (guard {Γ} {r} {reindex {Γ} {Θ} {r} A (compose {Γ} {Δ} {Θ} σ τ)} {term-sub {Γ} {Δ} t τ} q) i)
    ; product-sub = λ {Γ} {Δ} {a} {b} A B σ T e base fresh hb ht p i → N.ty {Γ} {max (suc a) b}
        (R.product-sub {N.rawCon Γ} {N.rawCon Δ} {a} {b} (N.rawTy A) (N.rawTy B) (N.rawSub σ) (N.rawTy T)
          (λ j → N.rawTy {Γ} {a} (e j)) (N.rawSub base) (N.rawTm fresh)
          (λ j → N.rawSub {N.ext Γ {a} T} {Δ} (hb j)) (λ j → N.rawTm {N.ext Γ {a} T} (ht j))
          (guard {N.ext Γ {a} T} {a} {reindex {N.ext Γ {a} T} {Δ} {a} A base} {fresh} p) i)
    }

lift : Raw.Model → Target.Model
lift raw = Lift.model raw
