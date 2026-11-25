{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchDelayedOperations where

-- Actual native programs for ALL delayed natural-model point operations.
-- The135 reference rules stay a prefix; further equation rules are an
-- explicit finite extension. Native typing holds on arbitrary input data
-- and premise inhabitants. Scoped semantics is proved separately.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Nat.Base using (_+_)
import ChurchRuleSyntax as Rule
import ChurchRuleExtension as Extension
import ChurchRuleNotation as V
import CombinatoryDelayedPatterns as D
import CombinatoryDelayedPointRules as Points
open import CombinatoryImageRules using (Tuple; []; lookup)
import NativeChurchTree as Tree
import NativeChurchPatterns as Pattern
import NativeChurchRuleMethods as M
import NativeChurchProofFamily as Family
import NativeChurchRuleApplication as Apply
import NativeChurchOperationPrograms as Operations
import NativeChurchDataPrograms as Data
import NativeChurchRuleFold as Fold
import NativeChurchCertificateInterface as Interface
import NativeTyping as N
import NativeLeibniz as L
import BoundedReduction as R
private variable n l : Nat

data Operation : Set where
  context-base context-extend type-base term-base sub-base type-universe type-product type-decode type-action term-universe term-newest term-application term-action sub-empty sub-identity sub-weakening sub-pair sub-compose term-convert type-context term-context sub-context : Operation

schema : Operation → Rule.Rule
schema context-base = Points.context-base-schema
schema context-extend = Points.context-extend-schema
schema type-base = Points.type-base-schema
schema term-base = Points.term-base-schema
schema sub-base = Points.sub-base-schema
schema type-universe = Points.type-universe-schema
schema type-product = Points.type-product-schema
schema type-decode = Points.type-decode-schema
schema type-action = Points.type-action-schema
schema term-universe = Points.term-universe-schema
schema term-newest = Points.term-newest-schema
schema term-application = Points.term-application-schema
schema term-action = Points.term-action-schema
schema sub-empty = Points.sub-empty-schema
schema sub-identity = Points.sub-identity-schema
schema sub-weakening = Points.sub-weakening-schema
schema sub-pair = Points.sub-pair-schema
schema sub-compose = Points.sub-compose-schema
schema term-convert = Points.term-convert-schema
schema type-context = Points.type-context-schema
schema term-context = Points.term-context-schema
schema sub-context = Points.sub-context-schema

point-index : Operation → Fin 157
point-index context-base = Points.context-base-index
point-index context-extend = Points.context-extend-index
point-index type-base = Points.type-base-index
point-index term-base = Points.term-base-index
point-index sub-base = Points.sub-base-index
point-index type-universe = Points.type-universe-index
point-index type-product = Points.type-product-index
point-index type-decode = Points.type-decode-index
point-index type-action = Points.type-action-index
point-index term-universe = Points.term-universe-index
point-index term-newest = Points.term-newest-index
point-index term-application = Points.term-application-index
point-index term-action = Points.term-action-index
point-index sub-empty = Points.sub-empty-index
point-index sub-identity = Points.sub-identity-index
point-index sub-weakening = Points.sub-weakening-index
point-index sub-pair = Points.sub-pair-index
point-index sub-compose = Points.sub-compose-index
point-index term-convert = Points.term-convert-index
point-index type-context = Points.type-context-index
point-index term-context = Points.term-context-index
point-index sub-context = Points.sub-context-index

point-agrees : (o : Operation) → Points.rules (point-index o) ≡ schema o
point-agrees context-base = refl
point-agrees context-extend = refl
point-agrees type-base = refl
point-agrees term-base = refl
point-agrees sub-base = refl
point-agrees type-universe = refl
point-agrees type-product = refl
point-agrees type-decode = refl
point-agrees type-action = refl
point-agrees term-universe = refl
point-agrees term-newest = refl
point-agrees term-application = refl
point-agrees term-action = refl
point-agrees sub-empty = refl
point-agrees sub-identity = refl
point-agrees sub-weakening = refl
point-agrees sub-pair = refl
point-agrees sub-compose = refl
point-agrees term-convert = refl
point-agrees type-context = refl
point-agrees term-context = refl
point-agrees sub-context = refl

output : (o : Operation) → Rule.Pattern (Rule.variables (schema o))
output context-base = D.base-context V.v0
output context-extend = D.extend V.v0 V.v1 V.v2
output type-base = D.base-type V.v2
output term-base = D.base-term V.v1
output sub-base = D.base-sub V.v2
output type-universe = D.universe-type V.v1
output type-product = D.product V.v1 V.v2 V.v3 V.v4
output type-decode = D.decode V.v1 V.v2
output type-action = D.type-action V.v1 V.v3 V.v4
output term-universe = D.universe-term V.v1
output term-newest = D.newest
output term-application = D.application V.v1 V.v2 V.v3 V.v4 V.v5 V.v6
output term-action = D.term-action V.v1 V.v2 V.v5
output sub-empty = D.empty-sub V.v0
output sub-identity = D.identity-sub V.v0
output sub-weakening = D.weakening V.v0 V.v1 V.v2
output sub-pair = D.pair V.v2 V.v3 V.v4 V.v5
output sub-compose = D.compose V.v1 V.v3 V.v4
output term-convert = V.v1
output type-context = V.v3
output term-context = V.v2
output sub-context = V.v4

data-program : (r : Nat) → Operation → N.Term n
data-program r o = Data.program r (output o)
data-program-typed : (Γ : N.Context n) (r : Nat) (o : Operation)
  → N.Typ Γ (data-program r o) (Data.type r (Rule.variables (schema o)))
data-program-typed Γ r o = Data.program-typed Γ r (output o)
data-apply : (r : Nat) (o : Operation) → (Fin (Rule.variables (schema o)) → N.Term n) → N.Term n
data-apply r o xs = Data.apply r (output o) xs
data-typed : {Γ : N.Context n} (r : Nat) (o : Operation)
  (xs : Fin (Rule.variables (schema o)) → N.Term n)
  → (∀ i → N.Typ Γ (xs i) (Tree.code-type r))
  → N.Typ Γ (data-apply r o xs) (Tree.code-type r)
data-typed r o xs = Data.apply-typed r (output o) xs
data-beta : (r : Nat) (o : Operation) (xs : Fin (Rule.variables (schema o)) → N.Term n)
  → R.Steps (data-apply r o xs) (Pattern.compile r xs (output o))
data-beta r o xs = Data.apply-beta r (output o) xs

module Selected {k : Nat} (rules : Fin k → Rule.Rule)
  (index : Operation → Fin k) (agrees : (o : Operation) → rules (index o) ≡ schema o) where
  module At (r q : Nat) where
    module Kernel = Operations.Table r q rules
    proof-type : N.Term n → N.Term n
    proof-type = M.proof-type r q rules
    proof-rank = M.proof-rank r q rules
    private module Chosen (o : Operation) = Kernel.Selected (schema o) (index o) (agrees o)
    program : Operation → N.Term n
    program o = Chosen.closed o
    program-type : Operation → N.Term n
    program-type o = Chosen.closed-type o
    program-typed : (Γ : N.Context n) (o : Operation)
      → N.Typ Γ (program o) (program-type o)
    program-typed Γ o = Chosen.closed-typed o Γ
    program-rank : Operation → Nat
    program-rank o = Chosen.closed-rank o
    program-sorted : (Γ : N.Context n) (o : Operation)
      → N.Typ Γ (program-type o) (R.U (program-rank o))
    program-sorted Γ o = Chosen.closed-sorted o Γ
    method-typed : (Γ : N.Context n) (o : Operation)
      → N.Typ Γ (program o) (M.method r (schema o) (Family.family r q rules))
    method-typed Γ o = Chosen.method-typed o Γ
    apply : (o : Operation) → (Fin (Rule.variables (schema o)) → N.Term n)
      → (Fin (Rule.premises (schema o)) → N.Term n) → N.Term n
    apply o = Chosen.invoke o
    typed : {Γ : N.Context n} (o : Operation)
      (xs : Fin (Rule.variables (schema o)) → N.Term n)
      (ps : Fin (Rule.premises (schema o)) → N.Term n)
      → (∀ j → N.Typ Γ (xs j) (Tree.code-type r))
      → (∀ j → N.Typ Γ (ps j) (proof-type (Pattern.compile r xs (Rule.premise (schema o) j))))
      → N.Typ Γ (apply o xs ps) (proof-type (Pattern.compile r xs (Rule.conclusion (schema o))))
    typed o = Chosen.typed o

    -- Transparent runtime projections remain the original constructor and
    -- its literal finite sequence of applications after proof consolidation.
    program-definition : (o : Operation) → program {n} o ≡ Kernel.program (index o)
    program-definition o = refl
    apply-definition : (o : Operation)
      (xs : Fin (Rule.variables (schema o)) → N.Term n)
      (ps : Fin (Rule.premises (schema o)) → N.Term n)
      → apply o xs ps ≡ Apply.premises (Rule.premises (schema o))
          (Apply.parameters (Rule.variables (schema o)) (Kernel.program (index o)) xs) ps
    apply-definition o xs ps = refl

    -- The added equations are part of the SAME recoded family. There is no
    -- operation/lowering fusion assumption for arbitrary Church inhabitants.
    open Kernel public using (recode; recode-typed; recode-applied; recode-pattern)

-- The complete concrete table is instantiated AFTER checking the uniform
-- selected-operation theorem. This avoids unfolding its135-rule prefix
-- during every native classifier comparison.
module With (additional : Tuple Rule.Rule l) where
  rules : Fin (157 + l) → Rule.Rule
  rules = lookup (Extension.append Points.schemas additional)
  index : Operation → Fin (157 + l)
  index o = Extension.include l (point-index o)
  agrees : (o : Operation) → rules (index o) ≡ schema o
  agrees o = Extension.agrees Points.schemas additional (point-index o) ∙ point-agrees o
  module Programs = Selected rules index agrees
  open Programs public
  module Church = Interface.Table rules

-- Actual157-method instance, before adjoining the finite equation table.
-- With above also applies to that later complete table without changing any
-- of the point operations or requiring a native comparison theorem.
module PointsOnly = With []
