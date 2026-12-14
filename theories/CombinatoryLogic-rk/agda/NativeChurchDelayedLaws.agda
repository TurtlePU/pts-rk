{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchDelayedLaws where

-- Actual native law constructors in the SAME finite Church family as the
-- delayed point operations. Arbitrary native fields and premise inhabitants
-- are allowed. Semantic admissibility of these equations is separate.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Nat.Base using (_+_)
open import CombinatoryImageRules using (Tuple; lookup)
import ChurchRuleSyntax as Rule
import ChurchRuleExtension as Extension
import CombinatoryDelayedPointRules as PointRules
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedLawRules as Laws
import NativeChurchDelayedOperations as Point
import NativeChurchOperationPrograms as Operations
import NativeChurchRuleMethods as M
import NativeChurchProofFamily as Family
import NativeChurchPatterns as Pattern
import NativeChurchTree as Tree
import NativeChurchCertificateInterface as Interface
import NativeTyping as N
import BoundedReduction as R
private variable n : Nat

data Law : Set where
  context-reflexivity type-reflexivity type-symmetry type-transitivity term-reflexivity term-symmetry term-transitivity sub-reflexivity sub-symmetry sub-transitivity identity-left identity-right associativity empty-uniqueness type-identity type-composition term-identity term-composition universe-action universe-term-action decode-universe decode-action product-action application-action weakening-pair newest-pair pair-eta pair-composition context-extension-congruence product-congruence decode-congruence type-action-congruence term-action-congruence application-congruence composition-congruence pair-congruence weakening-congruence identity-context-congruence empty-context-congruence type-equality-context term-equality-context sub-equality-context base-type-equality base-term-equality base-sub-equality : Law

schema : Law → Rule.Rule
schema context-reflexivity = Laws.context-reflexivity-schema
schema type-reflexivity = Laws.type-reflexivity-schema
schema type-symmetry = Laws.type-symmetry-schema
schema type-transitivity = Laws.type-transitivity-schema
schema term-reflexivity = Laws.term-reflexivity-schema
schema term-symmetry = Laws.term-symmetry-schema
schema term-transitivity = Laws.term-transitivity-schema
schema sub-reflexivity = Laws.sub-reflexivity-schema
schema sub-symmetry = Laws.sub-symmetry-schema
schema sub-transitivity = Laws.sub-transitivity-schema
schema identity-left = Laws.identity-left-schema
schema identity-right = Laws.identity-right-schema
schema associativity = Laws.associativity-schema
schema empty-uniqueness = Laws.empty-uniqueness-schema
schema type-identity = Laws.type-identity-schema
schema type-composition = Laws.type-composition-schema
schema term-identity = Laws.term-identity-schema
schema term-composition = Laws.term-composition-schema
schema universe-action = Laws.universe-action-schema
schema universe-term-action = Laws.universe-term-action-schema
schema decode-universe = Laws.decode-universe-schema
schema decode-action = Laws.decode-action-schema
schema product-action = Laws.product-action-schema
schema application-action = Laws.application-action-schema
schema weakening-pair = Laws.weakening-pair-schema
schema newest-pair = Laws.newest-pair-schema
schema pair-eta = Laws.pair-eta-schema
schema pair-composition = Laws.pair-composition-schema
schema context-extension-congruence = Laws.context-extension-congruence-schema
schema product-congruence = Laws.product-congruence-schema
schema decode-congruence = Laws.decode-congruence-schema
schema type-action-congruence = Laws.type-action-congruence-schema
schema term-action-congruence = Laws.term-action-congruence-schema
schema application-congruence = Laws.application-congruence-schema
schema composition-congruence = Laws.composition-congruence-schema
schema pair-congruence = Laws.pair-congruence-schema
schema weakening-congruence = Laws.weakening-congruence-schema
schema identity-context-congruence = Laws.identity-context-congruence-schema
schema empty-context-congruence = Laws.empty-context-congruence-schema
schema type-equality-context = Laws.type-equality-context-schema
schema term-equality-context = Laws.term-equality-context-schema
schema sub-equality-context = Laws.sub-equality-context-schema
schema base-type-equality = Laws.base-type-equality-schema
schema base-term-equality = Laws.base-term-equality-schema
schema base-sub-equality = Laws.base-sub-equality-schema

index : Law → Fin 236
index context-reflexivity = Laws.context-reflexivity-index
index type-reflexivity = Laws.type-reflexivity-index
index type-symmetry = Laws.type-symmetry-index
index type-transitivity = Laws.type-transitivity-index
index term-reflexivity = Laws.term-reflexivity-index
index term-symmetry = Laws.term-symmetry-index
index term-transitivity = Laws.term-transitivity-index
index sub-reflexivity = Laws.sub-reflexivity-index
index sub-symmetry = Laws.sub-symmetry-index
index sub-transitivity = Laws.sub-transitivity-index
index identity-left = Laws.identity-left-index
index identity-right = Laws.identity-right-index
index associativity = Laws.associativity-index
index empty-uniqueness = Laws.empty-uniqueness-index
index type-identity = Laws.type-identity-index
index type-composition = Laws.type-composition-index
index term-identity = Laws.term-identity-index
index term-composition = Laws.term-composition-index
index universe-action = Laws.universe-action-index
index universe-term-action = Laws.universe-term-action-index
index decode-universe = Laws.decode-universe-index
index decode-action = Laws.decode-action-index
index product-action = Laws.product-action-index
index application-action = Laws.application-action-index
index weakening-pair = Laws.weakening-pair-index
index newest-pair = Laws.newest-pair-index
index pair-eta = Laws.pair-eta-index
index pair-composition = Laws.pair-composition-index
index context-extension-congruence = Laws.context-extension-congruence-index
index product-congruence = Laws.product-congruence-index
index decode-congruence = Laws.decode-congruence-index
index type-action-congruence = Laws.type-action-congruence-index
index term-action-congruence = Laws.term-action-congruence-index
index application-congruence = Laws.application-congruence-index
index composition-congruence = Laws.composition-congruence-index
index pair-congruence = Laws.pair-congruence-index
index weakening-congruence = Laws.weakening-congruence-index
index identity-context-congruence = Laws.identity-context-congruence-index
index empty-context-congruence = Laws.empty-context-congruence-index
index type-equality-context = Laws.type-equality-context-index
index term-equality-context = Laws.term-equality-context-index
index sub-equality-context = Laws.sub-equality-context-index
index base-type-equality = Laws.base-type-equality-index
index base-term-equality = Laws.base-term-equality-index
index base-sub-equality = Laws.base-sub-equality-index

agrees : (l : Law) → Laws.rules (index l) ≡ schema l
agrees context-reflexivity = refl
agrees type-reflexivity = refl
agrees type-symmetry = refl
agrees type-transitivity = refl
agrees term-reflexivity = refl
agrees term-symmetry = refl
agrees term-transitivity = refl
agrees sub-reflexivity = refl
agrees sub-symmetry = refl
agrees sub-transitivity = refl
agrees identity-left = refl
agrees identity-right = refl
agrees associativity = refl
agrees empty-uniqueness = refl
agrees type-identity = refl
agrees type-composition = refl
agrees term-identity = refl
agrees term-composition = refl
agrees universe-action = refl
agrees universe-term-action = refl
agrees decode-universe = refl
agrees decode-action = refl
agrees product-action = refl
agrees application-action = refl
agrees weakening-pair = refl
agrees newest-pair = refl
agrees pair-eta = refl
agrees pair-composition = refl
agrees context-extension-congruence = refl
agrees product-congruence = refl
agrees decode-congruence = refl
agrees type-action-congruence = refl
agrees term-action-congruence = refl
agrees application-congruence = refl
agrees composition-congruence = refl
agrees pair-congruence = refl
agrees weakening-congruence = refl
agrees identity-context-congruence = refl
agrees empty-context-congruence = refl
agrees type-equality-context = refl
agrees term-equality-context = refl
agrees sub-equality-context = refl
agrees base-type-equality = refl
agrees base-term-equality = refl
agrees base-sub-equality = refl

-- Check the constructor interface before substituting the full finite table.
module Selected {k : Nat} (rules : Fin k → Rule.Rule)
  (select : Law → Fin k) (correct : (l : Law) → rules (select l) ≡ schema l) where
  module At (r q : Nat) where
    module Kernel = Operations.Table r q rules
    private module Chosen (l : Law) = Kernel.Selected (schema l) (select l) (correct l)
    proof-type : N.Term n → N.Term n
    proof-type = M.proof-type r q rules
    proof-rank = M.proof-rank r q rules
    program : Law → N.Term n
    program l = Chosen.closed l
    program-type : Law → N.Term n
    program-type l = Chosen.closed-type l
    program-rank : Law → Nat
    program-rank l = Chosen.closed-rank l
    program-typed : (Γ : N.Context n) (l : Law)
      → N.Typ Γ (program l) (program-type l)
    program-typed Γ l = Chosen.closed-typed l Γ
    program-sorted : (Γ : N.Context n) (l : Law)
      → N.Typ Γ (program-type l) (R.U (program-rank l))
    program-sorted Γ l = Chosen.closed-sorted l Γ
    method-typed : (Γ : N.Context n) (l : Law)
      → N.Typ Γ (program l) (M.method r (schema l) (Family.family r q rules))
    method-typed Γ l = Chosen.method-typed l Γ
    apply : (l : Law) → (Fin (Rule.variables (schema l)) → N.Term n)
      → (Fin (Rule.premises (schema l)) → N.Term n) → N.Term n
    apply l = Chosen.invoke l
    typed : {Γ : N.Context n} (l : Law)
      (xs : Fin (Rule.variables (schema l)) → N.Term n)
      (ps : Fin (Rule.premises (schema l)) → N.Term n)
      → (∀ i → N.Typ Γ (xs i) (Tree.code-type r))
      → (∀ i → N.Typ Γ (ps i) (proof-type (Pattern.compile r xs (Rule.premise (schema l) i))))
      → N.Typ Γ (apply l xs ps) (proof-type (Pattern.compile r xs (Rule.conclusion (schema l))))
    typed l = Chosen.typed l
    program-is-constructor : (l : Law) → program {n} l ≡ Kernel.program (select l)
    program-is-constructor l = refl

-- All22 point methods use the same236-rule family, with unchanged data.
point-index : Point.Operation → Fin 236
point-index o = Extension.include 45 (Extension.include 34 (Point.point-index o))
point-agrees : (o : Point.Operation) → Laws.rules (point-index o) ≡ Point.schema o
point-agrees o = Extension.agrees Representation.schemas Laws.new-schemas
  (Extension.include 34 (Point.point-index o))
  ∙ Extension.agrees PointRules.schemas Representation.new-schemas (Point.point-index o)
  ∙ Point.point-agrees o

module Points = Point.Selected Laws.rules point-index point-agrees
module Equations = Selected Laws.rules index agrees

-- Explicit elimination contract: the motive and all236 point/equation
-- methods are supplied at the documented ranks. No old-family elimination
-- or arbitrary-native no-junk theorem is asserted.
module Church = Interface.Table Laws.rules
module Computation (r q : Nat) where
  module Kernel = Operations.Table r q Laws.rules
  open Kernel public using
    (program; program-typed; apply; apply-typed; apply-result; apply-beta;
     recode; recode-typed; recode-applied; recode-pattern)

-- Additional independently justified schemas extend the same family. This
-- preserves all point/law programs and keeps recoding homomorphic.
module With {l : Nat} (additional : Tuple Rule.Rule l) where
  rules : Fin (236 + l) → Rule.Rule
  rules = lookup (Extension.append Laws.schemas additional)
  law-index : Law → Fin (236 + l)
  law-index e = Extension.include {k = 236} l (index e)
  law-agrees : (e : Law) → rules (law-index e) ≡ schema e
  law-agrees e = Extension.agrees Laws.schemas additional (index e) ∙ agrees e
  operation-index : Point.Operation → Fin (236 + l)
  operation-index o = Extension.include {k = 236} l (point-index o)
  operation-agrees : (o : Point.Operation) → rules (operation-index o) ≡ Point.schema o
  operation-agrees o = Extension.agrees Laws.schemas additional (point-index o) ∙ point-agrees o
  module PointOperations = Point.Selected rules operation-index operation-agrees
  module LawOperations = Selected rules law-index law-agrees
  module Elimination = Interface.Table rules
  module Runtime (r q : Nat) where
    module Kernel = Operations.Table r q rules
    open Kernel public using
      (program; program-typed; apply; apply-typed; apply-result; apply-beta;
       recode; recode-typed; recode-applied; recode-pattern)
