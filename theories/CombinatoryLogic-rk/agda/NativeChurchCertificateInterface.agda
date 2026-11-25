{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchCertificateInterface where

-- A shared interface for the constructed generic native Church algebra.
-- Keeping the schema table abstract through this proof boundary avoids
-- repeatedly expanding large concrete method telescopes during elaboration.
-- The executable constructors, handler fold and original beta laws are the
-- existing uniform definitions, with no extra axiom or theorem premise.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatoryDataTree as D
import ChurchRuleSyntax as Rule
import NativeChurchTree as Tree
import NativeChurchRuleMethods as Method
import NativeChurchRuleQuotation as Quote
import NativeChurchRuleFold as Fold
import NativeChurchConstructorMethods as Constructors
import NativeChurchProofFamily as Family
import NativeTelescopeFold as Telescope
import NativeTyping as N
import BoundedReduction as Raw
private variable n m s t : Nat


module Table {k : Nat} (rules : Fin k → Rule.Rule) where
  type : (r q : Nat) → D.Tree → N.Term n
  type r q J = Method.proof-type r q rules (Tree.encode r J)
  rank : (r q : Nat) → Nat
  rank r q = Method.proof-rank r q rules
  sorted : (Γ : N.Context n) (r q : Nat) (J : D.Tree)
    → N.Typ Γ (type r q J) (Raw.U (rank r q))
  sorted Γ r q J = Method.proof-sorted {Γ = Γ} {J = Tree.encode r J} r q rules (Tree.encode-typed Γ r J)

  program : (r q : Nat) {J : D.Tree} → Rule.Derivation rules J → N.Term n
  program r q {J} p = Quote.Construction.program r q rules J p
  typed : (Γ : N.Context n) (r q : Nat) {J : D.Tree} (p : Rule.Derivation rules J)
    → N.Typ Γ (program r q p) (type r q J)
  typed Γ r q {J} p = Quote.Construction.program-typed r q rules J Γ p

  -- Each schema has an ACTUAL closed native constructor. The arguments may
  -- be arbitrary native inhabitants of the premise Church types.
  construct-method : (r q : Nat) (i : Fin k) → N.Term n
  construct-method r q i = Constructors.Construction.construct r q rules i
  construct-method-typed : (Ω : N.Context n) (r q : Nat) (i : Fin k)
    → N.Typ Ω (construct-method r q i)
        (Method.method r (rules i) (Family.family r q rules))
  construct-method-typed Ω r q i = Constructors.Construction.typed r q rules i Ω

  -- Elimination is dependent on the entire encoded indexed judgment, and is
  -- valid for every native inhabitant, not only the external compiler image.
  eliminate : (f motive : N.Term n) → (Fin k → N.Term n) → N.Term n
  eliminate = Fold.fold k
  -- The native judgment itself may be ANY inhabitant of the data carrier;
  -- quoted scoped judgments below are just one specialization. This remains
  -- certificate elimination, not a quotient-respectfulness theorem.
  eliminate-at-typed : {Ω : N.Context n} (r q : Nat)
    {J f motive : N.Term n} (methods : Fin k → N.Term n)
    → N.Typ Ω f (Method.proof-type r q rules J)
    → N.Typ Ω motive (Method.predicate r q)
    → ((i : Fin k) → N.Typ Ω (methods i) (Method.method r (rules i) motive))
    → N.Typ Ω (eliminate f motive methods) (Raw.app motive J)
  eliminate-at-typed {Ω = Ω} r q {J} {f} {motive} methods =
    Fold.typed {Γ = Ω} {f = f} {P = motive} {J = J} r q rules methods

  eliminate-typed : {Ω : N.Context n} (r q : Nat) {J : D.Tree}
    {f motive : N.Term n} (methods : Fin k → N.Term n)
    → N.Typ Ω f (type r q J) → N.Typ Ω motive (Method.predicate r q)
    → ((i : Fin k) → N.Typ Ω (methods i) (Method.method r (rules i) motive))
    → N.Typ Ω (eliminate f motive methods) (Raw.app motive (Tree.encode r J))
  eliminate-typed {Ω = Ω} r q {J} {f} {motive} methods =
    eliminate-at-typed {Ω = Ω} r q {J = Tree.encode r J} {f = f} {motive = motive} methods

  private
    arguments : N.Term n → (Fin k → N.Term n) → Fin (suc k) → N.Term n
    arguments motive methods i = Raw.caseFin i motive methods

  result : (r q : Nat) {J : D.Tree} → Rule.Derivation rules J → (Fin m → N.Term n)
    → N.Term n → (Fin k → N.Term n) → N.Term n
  result {m = m} r q {J} p σ motive methods =
    Raw.replace (Telescope.filled (Quote.Construction.telescope r q rules J {n = m}) σ (arguments motive methods))
      (Quote.Construction.body r q rules J {n = m} p)

  beta : (r q : Nat) {J : D.Tree} (p : Rule.Derivation rules J) (σ : Fin m → N.Term n)
    (motive : N.Term n) (methods : Fin k → N.Term n)
    → Raw.Steps (eliminate (Raw.replace σ (program r q p)) motive methods) (result r q p σ motive methods)
  beta r q p σ motive methods = Fold.beta r q rules p σ motive methods

  module Certificates (Judgment : Set) (index : Judgment → D.Tree)
    (Certificate : Judgment → Set)
    (represented : (J : Judgment) → Certificate J → Rule.Derivation rules (index J)) where
    certificate-type : (r q : Nat) → Judgment → N.Term n
    certificate-type r q J = type r q (index J)
    certificate-sorted : (Ω : N.Context n) (r q : Nat) (J : Judgment)
      → N.Typ Ω (certificate-type r q J) (Raw.U (rank r q))
    certificate-sorted Ω r q J = sorted Ω r q (index J)
    certificate-program : (r q : Nat) (J : Judgment) → Certificate J → N.Term n
    certificate-program r q J p = program r q (represented J p)
    certificate-typed : (Ω : N.Context n) (r q : Nat) (J : Judgment) (p : Certificate J)
      → N.Typ Ω (certificate-program r q J p) (certificate-type r q J)
    certificate-typed Ω r q J p = typed Ω r q (represented J p)
    certificate-beta : (r q : Nat) (J : Judgment) (p : Certificate J) (σ : Fin m → N.Term n)
      (motive : N.Term n) (methods : Fin k → N.Term n)
      → Raw.Steps (eliminate (Raw.replace σ (certificate-program r q J p)) motive methods)
          (result r q (represented J p) σ motive methods)
    certificate-beta r q J p σ motive methods = beta r q (represented J p) σ motive methods
