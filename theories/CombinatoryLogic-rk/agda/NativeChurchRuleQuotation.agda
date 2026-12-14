{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRuleQuotation where

-- Closed, rank-indexed native inhabitants of the finite indexed Church family.
-- Their constructor-method binders are the actual fixed method telescope.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as Rule
import CatalogueStages as St
import CombinatoryDataTree as Data
import NativeChurchTree as Tree
import NativeChurchTreeNaturality as TreeNatural
import NativeChurchRuleMethods as Method
import NativeChurchRuleNaturality as Natural
import NativeChurchRuleElimination as Eliminate
import NativeArrowTelescope as Arrows
import NativeCatalogueTelescope as T
import NativeTelescopeFold as Fold
import NativeTyping as N
import NativeSubstitution as Sub
import NativeLeibniz as L
import BoundedReduction as R
private variable n k : Nat

module Construction (r q : Nat) (rules : Fin k → Rule.Rule) (J : Data.Tree) where
  ranks : Fin k → Nat
  ranks i = Method.method-rank r q (rules i)
  types : Fin k → N.Term (suc n)
  types i = Method.method r (rules i) (R.var fzero)
  result : N.Term (suc n)
  result = R.app (R.var fzero) (R.shift (Tree.encode r J))
  methods : T.Telescope (suc n) (Arrows.ranks k ranks) q
  methods = Arrows.telescope {q = q} k ranks types result
  telescope : T.Telescope n (L.predicate-rank (Tree.code-rank r) St.∷ Arrows.ranks k ranks) q
  telescope = T.bind (Method.predicate r q) methods

  context : N.Context n → N.Context (Fold.scope k (suc n))
  context Γ = Fold.last-context (N.extend Γ (Method.predicate r q)) methods
  predicate : N.Term (Fold.scope k (suc n))
  predicate = R.var (Arrows.raise k fzero)
  handlers : Fin k → N.Term (Fold.scope k (suc n))
  handlers i = R.var (Arrows.parameter k i)

  methods-typed : (Γ : N.Context n) → T.Typed (N.extend Γ (Method.predicate r q)) methods
  methods-typed Γ = Arrows.typed {q = q} k ranks types result
    (λ i → Method.method-sorted r q (rules i) (N.lookup-var fzero))
    (L.arrow-apply (N.lookup-var fzero) (Sub.weakening (Tree.encode-typed Γ r J)))

  telescope-typed : (Γ : N.Context n) → T.Typed Γ telescope
  telescope-typed Γ = L.motive-sorted q (Tree.code-sorted Γ r) , methods-typed Γ

  predicate-typed : (Γ : N.Context n) → N.Typ (context Γ) predicate (Method.predicate r q)
  predicate-typed Γ = Arrows.weaken {q = q} k ranks types result (N.lookup-var fzero)

  handlers-typed : (Γ : N.Context n) (i : Fin k)
    → N.Typ (context Γ) (handlers i) (Method.method r (rules i) predicate)
  handlers-typed Γ i = subst (N.Typ (context Γ) (handlers i))
    (Natural.method (Arrows.raise k) r (rules i) (R.var fzero))
    (Arrows.parameter-typed {q = q} k ranks types result i)

  result-exact : {n : Nat} → Fold.last-type (methods {n = n}) ≡ R.app (predicate {n = n}) (Tree.encode r J)
  result-exact {n = n} = Arrows.last-exact {q = q} k ranks (types {n = n}) (result {n = n})
    ∙ cong (R.app predicate)
      (cong (R.rename (Arrows.raise k)) (TreeNatural.encode-rename fsuc r J)
        ∙ TreeNatural.encode-rename (Arrows.raise k) r J)

  body : Rule.Derivation rules J → N.Term (Fold.scope k (suc n))
  body = Eliminate.derive r rules handlers

  body-typed : (Γ : N.Context n) (d : Rule.Derivation rules J)
    → N.Typ (context Γ) (body d) (Fold.last-type methods)
  body-typed {n = n} Γ d = subst (N.Typ (context Γ) (body {n = n} d)) (sym (result-exact {n = n}))
    (Eliminate.typed r q rules handlers (predicate-typed Γ) (handlers-typed Γ) d)

  program : Rule.Derivation rules J → N.Term n
  program {n = n} d = Fold.close (telescope {n = n}) (body {n = n} d)

  program-typed : (Γ : N.Context n) (d : Rule.Derivation rules J)
    → N.Typ Γ (program d) (Method.proof-type r q rules (Tree.encode r J))
  program-typed {n = n} Γ d = subst (N.Typ Γ (program {n = n} d))
    (cong (R.pi (Method.predicate r q)) (Arrows.exact {q = q} k ranks (types {n = n}) (result {n = n})))
    (Fold.close-typed (telescope {n = n}) (telescope-typed Γ) (body-typed Γ d))
