{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchConstructorMethods where

-- Internalize every constructor: actual native terms for the full method
-- telescope of the Church proof family's own predicate.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero)
import ChurchRuleSyntax as Rule
import NativeChurchTree as Tree
import NativeChurchPatterns as Pattern
import NativeChurchRuleMethods as M
import NativeChurchRuleNaturality as Natural
import NativeChurchProofNaturality as ProofNatural
import NativeChurchProofFamily as Family
import NativeChurchRuleConstructors as Constructors
import NativeArrowTelescope as Arrows
import NativeCatalogueTelescope as T
import NativeTelescopeFold as Fold
import NativeTyping as N
import BoundedReduction as R
private variable n k : Nat

abstract-parameters : (r v : Nat) → N.Term (M.scope v n) → N.Term n
abstract-parameters r zero b = b
abstract-parameters r (suc v) b = abstract-parameters r v (R.lam (Tree.code-type r) b)
abstract-typed : {Γ : N.Context n} (r v : Nat) {b B : N.Term (M.scope v n)}
  → N.Typ (M.context r v Γ) b B
  → N.Typ Γ (abstract-parameters r v b) (M.quantify r v B)
abstract-typed r zero p = p
abstract-typed {Γ = Γ} r (suc v) p = abstract-typed r v
  (N.abstraction (Tree.code-sorted (M.context r v Γ) r) p)

module Construction (r q : Nat) (rules : Fin k → Rule.Rule) (i : Fin k) where
  schema : Rule.Rule
  schema = rules i
  v p rank : Nat
  v = Rule.variables schema
  p = Rule.premises schema
  rank = M.proof-rank r q rules

  parameters : Fin v → N.Term (M.scope v n)
  parameters j = R.var (M.slot j)
  types : Fin p → N.Term (M.scope v n)
  types j = M.proof-type r q rules (Pattern.compile r parameters (Rule.premise schema j))
  result : N.Term (M.scope v n)
  result = M.proof-type r q rules (Pattern.compile r parameters (Rule.conclusion schema))
  telescope : T.Telescope (M.scope v n) (Arrows.ranks p (λ _ → rank)) rank
  telescope = Arrows.telescope {q = rank} p (λ _ → rank) types result
  context : N.Context n → N.Context (Fold.scope p (M.scope v n))
  context Γ = Fold.last-context (M.context r v Γ) telescope

  arguments : Fin v → N.Term (Fold.scope p (M.scope v n))
  arguments j = R.rename (Arrows.raise p) (parameters j)
  proofs : Fin p → N.Term (Fold.scope p (M.scope v n))
  proofs j = R.var (Arrows.parameter p j)
  body : N.Term (Fold.scope p (M.scope v n))
  body = Constructors.Constructor.construct r q rules i arguments proofs
  construct : N.Term n
  construct = abstract-parameters r v (Fold.close telescope body)

  index-rename : (pat : Rule.Pattern v)
    → R.rename (Arrows.raise p) (M.proof-type r q rules (Pattern.compile r (parameters {n = n}) pat))
      ≡ M.proof-type r q rules (Pattern.compile r arguments pat)
  index-rename pat = ProofNatural.rename (Arrows.raise p) r q rules (Pattern.compile r parameters pat)
    ∙ cong (M.proof-type r q rules) (Natural.pattern-rename (Arrows.raise p) r parameters pat)

  typed-body : (Γ : N.Context n)
    → N.Typ (context Γ) body (Fold.last-type telescope)
  typed-body Γ = subst (N.Typ (context Γ) body)
    (sym (index-rename (Rule.conclusion schema)) ∙ sym (Arrows.last-exact {q = rank} p (λ _ → rank) types result))
    (Constructors.Constructor.typed r q rules i arguments proofs
      (λ j → Arrows.weaken {q = rank} p (λ _ → rank) types result (M.slot-typed Γ r v j))
      (λ j → subst (N.Typ (context Γ) (proofs j)) (index-rename (Rule.premise schema j))
        (Arrows.parameter-typed {q = rank} p (λ _ → rank) types result j)))

  typed-telescope : (Γ : N.Context n) → T.Typed (M.context r v Γ) telescope
  typed-telescope Γ = Arrows.typed {q = rank} p (λ _ → rank) types result
    (λ j → M.proof-sorted r q rules (Pattern.typed r parameters (M.slot-typed Γ r v) (Rule.premise schema j)))
    (M.proof-sorted r q rules (Pattern.typed r parameters (M.slot-typed Γ r v) (Rule.conclusion schema)))

  typed-constructor : (Γ : N.Context n) → N.Typ Γ construct (Family.constructor-type r q rules schema)
  typed-constructor Γ = abstract-typed r v
    (subst (N.Typ (M.context r v Γ) (Fold.close telescope body))
      (Arrows.exact {q = rank} p (λ _ → rank) types result)
      (Fold.close-typed telescope (typed-telescope Γ) (typed-body Γ)))

  typed : (Γ : N.Context n)
    → N.Typ Γ construct (M.method r schema (Family.family r q rules))
  typed Γ = N.conversion (typed-constructor Γ)
    (M.method-sorted r rank schema (Family.family-typed Γ r q rules))
    (N.beta-sym (Family.method-beta r q rules schema))
