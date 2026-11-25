{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsChurchApplicationLaws where

-- The two actual native application/embedding paths compute to the same
-- whole value code. This theorem concerns represented inputs; no native
-- choice no-junk or extensional equality of Church functions is asserted.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import NativeRanks using (max-left; max-right; max-least)
import PTSNormal as P
import PTSFragments as F
import PTSFragmentsTyped as Typed
import PTSFragmentsApplication as Application
import PTSFragmentsChurchApplication as Church
import NativeFiniteEnumeratedTables as Tables
import NativeTyping as Native
import NativeConfluence as Confluence
import BoundedReduction as Raw
private variable n : Nat

module Cumulative (gf gx hf hx : Nat) (pf : gf ≤ hf) (px : gx ≤ hx)
  (Γ : F.Con (max gf gx)) {a b : Nat}
  (A : P.Ty (F.readCon Γ) a) (B : P.Ty (P.ext (F.readCon Γ) A) b)
  (data-rank : Nat) where
  joined : max gf gx ≤ max hf hx
  joined = max-least (≤-trans pf (max-left hf hx)) (≤-trans px (max-right hf hx))
  module Small = Church.At gf gx Γ A B data-rank
  module Large = Church.At hf hx (F.includeCon joined Γ) A B data-rank
  output-inclusion : Small.output-grade ≤ Large.output-grade
  output-inclusion = Application.AppGrade-monotone pf px
  module Functions = Tables.Unary data-rank Small.functions Large.functions (Typed.include pf)
  module Arguments = Tables.Unary data-rank Small.arguments Large.arguments (Typed.include px)
  include-result : F.Tm Small.output-context → F.Tm Large.output-context
  include-result = F.includeTm {Γ = Small.output-context} output-inclusion
  module Results = Tables.Unary data-rank Small.results Large.results include-result
  apply-include : (f : Small.Functions) (x : Small.Arguments)
    → include-result (Small.apply f x) ≡ Large.apply (Typed.include pf f) (Typed.include px x)
  apply-include f x = refl
  after : Small.Functions → Small.Arguments → Native.Term n
  after f x = Raw.app Results.program
    (Raw.app (Raw.app Small.Program.program (Small.code-function f)) (Small.code-argument x))
  before : Small.Functions → Small.Arguments → Native.Term n
  before f x = Raw.app (Raw.app Large.Program.program (Raw.app Functions.program (Small.code-function f)))
    (Raw.app Arguments.program (Small.code-argument x))
  after-computes : (f : Small.Functions) (x : Small.Arguments)
    → Raw.Steps (after {n = n} f x)
        (Large.code-result (Large.apply (Typed.include pf f) (Typed.include px x)))
  after-computes f x = Raw.steps-trans (Raw.steps-app Raw.done (Small.computes f x))
    (Results.computes (Small.apply f x))
  before-computes : (f : Small.Functions) (x : Small.Arguments)
    → Raw.Steps (before {n = n} f x)
        (Large.code-result (Large.apply (Typed.include pf f) (Typed.include px x)))
  before-computes f x = Raw.steps-trans
    (Raw.steps-app (Raw.steps-app Raw.done (Functions.computes f)) (Arguments.computes x))
    (Large.computes (Typed.include pf f) (Typed.include px x))
  commute : (f : Small.Functions) (x : Small.Arguments)
    → Native.Beta (after {n = n} f x) (before f x)
  commute f x = Confluence.common-reduct-beta (after-computes f x) (before-computes f x)
