{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchElementary where

-- Checked finite elementary expressions for the complete encoder and native
-- quotation bounds. Only the prefix-rate abstraction needs an explicit rewrite.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_)
open import ElementaryBounds
import CombinatoryCompilerCost as Compiler
import CombinatoryChurchConstructionCost as Construction
import CombinatoryChurchQuotationCost as Quotation
import CombinatoryChurchPayload as Payload

private
  inc : Function → Function
  inc f = literal 1 ⊕ f
  node : Function → Function → Function
  node r n = literal 32 ⊕ (literal 4 ⊗ r ⊕ n)
  prefix : Function → Function → Function → Function
  prefix n r h = change
    (inc (node (literal 10 ⊕ r) n) ⊕
      ((literal 6 ⊕ node (literal 10 ⊕ r) n ⊗ exponential 4 (literal 6 ⊕ h)) ⊗ exponential 3 (literal 6)))
    (λ x → Compiler.prefix-rate (value n x) (value r x) (value h x))
    (λ x → sym (Compiler.prefix-rate-formula (value n x) (value r x) (value h x)))
  rate : Function → Function → Function → Function → Function
  rate n r h w = change (inc (w ⊕ node (literal 10 ⊕ r) (literal 0)) ⊕ prefix n r h) (λ x → Compiler.rate (value n x) (value r x) (value h x) (value w x)) (λ _ → refl)
  type-local : Function → Function → Function
  type-local n N = change ((n ⊕ literal 4) ⊕
    (literal 4 ⊗ exponential 2 (inc N) ⊕ literal 2 ⊗ prefix n (N ⊗ literal 10) (literal 3 ⊕ N ⊗ literal 5))) (λ x → Construction.type-local (value n x) (value N x)) (λ _ → refl)
  type-budget : Function → Function → Function → Function
  type-budget n N d = change (type-local n N ⊗ exponential 3 (inc d)) (λ x → Construction.type-budget (value n x) (value N x) (value d x)) (λ _ → refl)
  shift : Function
  shift = change (exponential 4 (inc (input ⊗ literal 5)) ⊕
    node (input ⊗ literal 10) (inc (inc input)) ⊗ exponential 4 (inc (input ⊗ literal 5))) (Construction.shift-budget) (λ _ → refl)
  declaration-local : Function
  declaration-local = change (literal 4 ⊕ (exponential 2 (inc input) ⊕
    (inc input ⊕ (type-budget (inc input) input input ⊕ shift)))) (Construction.declaration-local) (λ _ → refl)
  declarations : Function
  declarations = change (declaration-local ⊗ exponential 2 (inc input)) (λ x → Construction.declaration-budget x x) (λ _ → refl)
  apparent : Function
  apparent = change (inc (input ⊕ exponential 2 (inc input))) (Construction.apparent-local) (λ _ → refl)
  family : Function
  family = change (inc (exponential 2 (inc input) ⊕ (exponential 2 (inc input) ⊕
    (type-budget (inc input) input input ⊕ (type-budget (inc input) input input ⊕
      prefix (inc input) (input ⊗ literal 10) (literal 3 ⊕ input ⊗ literal 5)))))) (Construction.family-budget) (λ _ → refl)
  code-height code-size code-payload : Function
  code-height = change (exponential 7 (inc input)) (Construction.code-height-budget) (λ _ → refl)
  code-size = change (exponential 4 (inc code-height)) (Construction.code-size-budget) (λ _ → refl)
  code-payload = change (node (input ⊗ literal 10) (inc input) ⊗ code-size) (Construction.code-payload-budget) (λ _ → refl)
  compiler-height compiler-work : Function
  compiler-height = change (code-height ⊗ literal 5 ⊕ (literal 3 ⊕ input ⊗ literal 5)) (Construction.compiler-height-budget) (λ _ → refl)
  compiler-work = change (rate (inc input) (input ⊗ literal 10) compiler-height declarations ⊗ code-size) (Construction.compiler-work-budget) (λ _ → refl)
  applied : Function
  applied = change (exponential 2 (inc input) ⊕ (exponential 2 (inc input) ⊕ (literal 2 ⊗ inc input ⊕
    (type-budget (inc input) input input ⊕ (family ⊕ code-payload))))) (Construction.applied-budget) (λ _ → refl)
  slot lambda application local : Function
  slot = change (inc (input ⊕ code-payload)) (Construction.slot-local) (λ _ → refl)
  lambda = change (inc (exponential 2 (inc input) ⊕ (inc input ⊕ (type-budget (inc input) input input ⊕ compiler-work)))) (Construction.lambda-local) (λ _ → refl)
  application = change (inc (apparent ⊗ input ⊕ applied)) (Construction.application-local) (λ _ → refl)
  local = change (slot ⊕ (lambda ⊕ application)) (Construction.encode-local) (λ _ → refl)

source-function : Function
source-function = change (inc (local ⊗ input ⊕ compiler-work)) (Construction.construction-budget) (λ _ → refl)
abstract
  source-certificate : Elementary Construction.construction-budget
  source-certificate = certificate source-function

payload-function : Function
payload-function = change ((literal 72 ⊕ input ⊗ literal 40) ⊗
  exponential 4 (literal 4 ⊕ exponential 7 (inc input) ⊗ literal 5)) (Payload.bound) (λ _ → refl)
abstract
  payload-certificate : Elementary Payload.bound
  payload-certificate = certificate payload-function

size-function : Function
size-function = change (literal 10 ⊕ literal 64 ⊗ payload-function) (Quotation.size-budget) (λ _ → refl)
abstract
  size-certificate : Elementary Quotation.size-budget
  size-certificate = certificate size-function

quotation-function : Nat → Function
quotation-function r = change (inc (source-function ⊕
  (literal 65 ⊗ payload-function ⊕ (literal (suc r) ⊕ (literal 64 ⊗ payload-function ⊕ size-function))))) (Quotation.construction-budget r) (λ _ → refl)
abstract
  quotation-certificate : (r : Nat) → Elementary (Quotation.construction-budget r)
  quotation-certificate r = certificate (quotation-function r)

source-monotone : {m n : Nat} → m ≤ n → Construction.construction-budget m ≤ Construction.construction-budget n
source-monotone {m} {n} = bound-monotone {f = Construction.construction-budget} source-certificate {m} {n}
size-monotone : {m n : Nat} → m ≤ n → Quotation.size-budget m ≤ Quotation.size-budget n
size-monotone {m} {n} = bound-monotone {f = Quotation.size-budget} size-certificate {m} {n}
quotation-monotone : (r : Nat) {m n : Nat} → m ≤ n
  → Quotation.construction-budget r m ≤ Quotation.construction-budget r n
quotation-monotone r {m} {n} = bound-monotone {f = Quotation.construction-budget r} (quotation-certificate r) {m} {n}
