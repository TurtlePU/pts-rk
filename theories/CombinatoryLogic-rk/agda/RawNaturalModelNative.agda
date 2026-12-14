{-# OPTIONS --cubical --safe --guardedness #-}
module RawNaturalModelNative where
open import PTSPrelude
import RawNaturalModel as Interface
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelLogical as L
import NormalizedSubstitution as NS
import NativeProductNaturality as P

native : Interface.Model
native = record
  { tyOf = λ {Γ} t → M.tyOf {Γ} t
  ; id = λ {Γ} → M.id {Γ}
  ; comp = λ {Γ} {Δ} {Θ} σ τ → NS.composeNF {Γ = M.context Θ} {Δ = M.context Δ} {Θ = M.context Γ} (M.wellformed Γ) σ τ
  ; eps = λ {Γ} → C.eps {Γ}
  ; subTy = λ {Γ} {Δ} {r} A σ → M.subTy {Γ} {Δ} {r} A σ
  ; subTm = λ {Γ} {Δ} t σ → M.subTm {Γ} {Δ} t σ
  ; fstS = λ {Γ} {Δ} {r} {A} σ → C.fstS {Γ} {Δ} {r} {A} σ
  ; sndS = λ {Γ} {Δ} {r} {A} σ → C.sndS {Γ} {Δ} {r} {A} σ
  ; pair = λ {Γ} {Δ} {r} {A} σ t p → C.pair {Γ} {Δ} {r} {A} σ t p
  ; universe = λ {Γ} r → M.universe {Γ} r
  ; univ = λ {Γ} r → M.univ {Γ} r
  ; El = λ {Γ} r t p → M.El {Γ} r t p
  ; Pi = λ {Γ} {a} {b} A B → M.Pi {Γ} {a} {b} A B
  ; id-left = λ {Γ} {Δ} σ → M.id-left {Γ} {Δ} σ
  ; id-right = λ {Γ} {Δ} σ → M.id-right {Γ} {Δ} σ
  ; assoc = λ {Γ} {Δ} {Θ} {Ξ} σ τ ν → NS.associative {Γ = M.context Ξ} {Δ = M.context Θ} {Θ = M.context Δ} {Ξ = M.context Γ} (M.wellformed Δ) (M.wellformed Γ) σ τ ν
  ; eps-unique = λ {Γ} σ → C.eps-unique {Γ} σ
  ; ty-id = λ {Γ} {r} A → M.ty-id {Γ} {r} A
  ; ty-comp = λ {Γ} {Δ} {Θ} {r} A σ τ → M.ty-comp {Γ} {Δ} {Θ} {r} A σ τ
  ; type-sub = λ {Γ} {Δ} t σ → M.type-sub {Γ} {Δ} t σ
  ; tm-id = λ {Γ} t → M.tm-id {Γ} t
  ; tm-comp = λ {Γ} {Δ} {Θ} t σ τ → M.tm-comp {Γ} {Δ} {Θ} t σ τ
  ; U-sub = λ {Γ} {Δ} σ r → L.U-sub {Γ} {Δ} σ r
  ; univ-sub = λ {Γ} {Δ} σ r → L.univ-sub {Γ} {Δ} σ r
  ; univ-type = λ {Γ} r → M.univ-type {Γ} r
  ; sndType = λ {Γ} {Δ} {r} {A} σ → C.sndType {Γ} {Δ} {r} {A} σ
  ; El-univ = λ {Γ} r → M.El-univ {Γ} r
  ; El-sub = λ {Γ} {Δ} σ r t p q → L.El-sub {Γ} {Δ} σ r t p q
  ; beta-fst = λ {Γ} {Δ} {r} {A} σ t p → C.beta-fst {Γ} {Δ} {r} {A} σ t p
  ; beta-snd = λ {Γ} {Δ} {r} {A} σ t p → C.beta-snd {Γ} {Δ} {r} {A} σ t p
  ; eta-pair = λ {Γ} {Δ} {r} {A} σ → C.eta-pair {Γ} {Δ} {r} {A} σ
  ; pair-guard-independent = λ {Γ} {Δ} {r} {A} σ t p q → C.pair-guard-independent {Γ} {Δ} {r} {A} σ t p q
  ; pair-comp-with-guard = λ {Γ} {Δ} {Θ} {r} {A} σ t p τ q → C.pair-comp-with-guard {Γ} {Δ} {Θ} {r} {A} σ t p τ q
  ; product-sub = λ {Γ} {Δ} {a} {b} A B σ T e base fresh hb ht p → P.product-sub {Γ} {Δ} {a} {b} A B σ T e base fresh hb ht p
  }
