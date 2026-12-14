{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchIndexedClosure where

-- Abstract an arbitrary, originally typed indexed Church-handler body.
-- The index is a genuine native tree term, not only a quoted closed tree.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as Rule
import CatalogueStages as St
import NativeChurchTree as Tree
import NativeChurchRuleMethods as Method
import NativeChurchRuleNaturality as Natural
import NativeArrowTelescope as Arrows
import NativeCatalogueTelescope as T
import NativeTelescopeFold as Fold
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R
private variable n k : Nat

module Construction (r q : Nat) (rules : Fin k → Rule.Rule) (J : N.Term n) where
  ranks : Fin k → Nat
  ranks i = Method.method-rank r q (rules i)
  types : Fin k → N.Term (suc n)
  types i = Method.method r (rules i) (R.var fzero)
  result : N.Term (suc n)
  result = R.app (R.var fzero) (R.shift J)
  methods : T.Telescope (suc n) (Arrows.ranks k ranks) q
  methods = Arrows.telescope {q = q} k ranks types result
  telescope : T.Telescope n (L.predicate-rank (Tree.code-rank r) St.∷ Arrows.ranks k ranks) q
  telescope = T.bind (Method.predicate r q) methods

  context : N.Context n → N.Context (Fold.scope k (suc n))
  context Γ = Fold.last-context (N.extend Γ (Method.predicate r q)) methods
  lift : N.Term n → N.Term (Fold.scope k (suc n))
  lift t = R.rename (Arrows.raise k) (R.shift t)
  predicate : N.Term (Fold.scope k (suc n))
  predicate = R.var (Arrows.raise k fzero)
  handlers : Fin k → N.Term (Fold.scope k (suc n))
  handlers i = R.var (Arrows.parameter k i)

  methods-typed : {Γ : N.Context n} → N.Typ Γ J (Tree.code-type r)
    → T.Typed (N.extend Γ (Method.predicate r q)) methods
  methods-typed hJ = Arrows.typed {q = q} k ranks types result
    (λ i → Method.method-sorted r q (rules i) (N.lookup-var fzero))
    (L.arrow-apply (N.lookup-var fzero) (Sub.weakening hJ))
  telescope-typed : {Γ : N.Context n} → N.Typ Γ J (Tree.code-type r) → T.Typed Γ telescope
  telescope-typed {Γ} hJ = L.motive-sorted q (Tree.code-sorted Γ r) , methods-typed hJ

  predicate-typed : (Γ : N.Context n) → N.Typ (context Γ) predicate (Method.predicate r q)
  predicate-typed Γ = Arrows.weaken {q = q} k ranks types result (N.lookup-var fzero)
  handlers-typed : (Γ : N.Context n) (i : Fin k)
    → N.Typ (context Γ) (handlers i) (Method.method r (rules i) predicate)
  handlers-typed Γ i = subst (N.Typ (context Γ) (handlers i))
    (Natural.method (Arrows.raise k) r (rules i) (R.var fzero))
    (Arrows.parameter-typed {q = q} k ranks types result i)
  lift-typed : {Γ : N.Context n} {t A : N.Term n} → N.Typ Γ t A
    → N.Typ (context Γ) (lift t) (lift A)
  lift-typed h = Arrows.weaken {q = q} k ranks types result (Sub.weakening h)

  result-exact : Fold.last-type methods ≡ R.app predicate (lift J)
  result-exact = Arrows.last-exact {q = q} k ranks types result

  close : N.Term (Fold.scope k (suc n)) → N.Term n
  close = Fold.close telescope
  close-typed : {Γ : N.Context n} {body : N.Term (Fold.scope k (suc n))}
    → N.Typ Γ J (Tree.code-type r) → N.Typ (context Γ) body (R.app predicate (lift J))
    → N.Typ Γ (close body) (Method.proof-type r q rules J)
  close-typed {Γ} {body} hJ hb = subst (N.Typ Γ (close body))
    (cong (R.pi (Method.predicate r q)) (Arrows.exact {q = q} k ranks types result))
    (Fold.close-typed telescope (telescope-typed hJ) (subst (N.Typ (context Γ) body) (sym result-exact) hb))
