{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchProofFamily where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as Rule
import NativeChurchTree as Tree
import NativeChurchPatterns as Pattern
import NativeChurchRuleMethods as M
import NativeChurchProofNaturality as Natural
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R
private variable m n k : Nat

family : (r q : Nat) → (Fin k → Rule.Rule) → N.Term n
family r q rules = R.lam (Tree.code-type r) (M.proof-type r q rules (R.var fzero))
family-typed : (Γ : N.Context n) (r q : Nat) (rules : Fin k → Rule.Rule)
  → N.Typ Γ (family r q rules) (M.predicate r (M.proof-rank r q rules))
family-typed Γ r q rules = N.abstraction (Tree.code-sorted Γ r)
  (M.proof-sorted r q rules (N.lookup-var fzero))

family-rename : (ρ : Fin m → Fin n) (r q : Nat) (rules : Fin k → Rule.Rule)
  → R.rename ρ (family r q rules) ≡ family r q rules
family-rename ρ r q rules = cong (R.lam (Tree.code-type r))
  (Natural.rename (R.liftRenaming ρ) r q rules (R.var fzero))
family-shift : (v : Nat) (r q : Nat) (rules : Fin k → Rule.Rule)
  → M.shift v (family {n = n} r q rules) ≡ family r q rules
family-shift zero r q rules = refl
family-shift (suc v) r q rules = cong R.shift (family-shift v r q rules) ∙ family-rename fsuc r q rules

family-beta : (r q : Nat) (rules : Fin k → Rule.Rule) (J : N.Term n)
  → N.Beta (R.app (family r q rules) J) (M.proof-type r q rules J)
family-beta r q rules J = subst (N.Beta (R.app (family r q rules) J))
  (Natural.replace (R.single J) r q rules (R.var fzero)) (N.beta-step R.beta)

assertion-beta : (r q v : Nat) (rules : Fin k → Rule.Rule) (p : Rule.Pattern v)
  → N.Beta (M.assertion r v (family {n = n} r q rules) p)
      (M.proof-type r q rules (Pattern.compile r (λ i → R.var (M.slot i)) p))
assertion-beta r q v rules p = subst
  (λ f → N.Beta (R.app f (Pattern.compile r (λ i → R.var (M.slot i)) p))
    (M.proof-type r q rules (Pattern.compile r (λ i → R.var (M.slot i)) p)))
  (sym (family-shift v r q rules)) (family-beta r q rules _)

arrows-beta : (v : Nat) (As Bs : Fin v → N.Term n) (Z W : N.Term n)
  → (∀ i → N.Beta (As i) (Bs i)) → N.Beta Z W
  → N.Beta (M.arrows v As Z) (M.arrows v Bs W)
arrows-beta zero As Bs Z W hs hz = hz
arrows-beta (suc v) As Bs Z W hs hz = A.beta-pi (hs fzero)
  (A.beta-rename fsuc (arrows-beta v (λ i → As (fsuc i)) (λ i → Bs (fsuc i)) Z W (λ i → hs (fsuc i)) hz))
quantify-beta : (r v : Nat) {A B : N.Term (M.scope v n)}
  → N.Beta A B → N.Beta (M.quantify r v A) (M.quantify r v B)
quantify-beta r zero p = p
quantify-beta r (suc v) p = quantify-beta r v (A.beta-pi {A = Tree.code-type r} N.beta-refl p)

constructor-type : (r q : Nat) (rules : Fin k → Rule.Rule) → Rule.Rule → N.Term n
constructor-type r q rules schema = M.quantify r (Rule.variables schema)
  (M.arrows (Rule.premises schema)
    (λ i → M.proof-type r q rules (Pattern.compile r (λ j → R.var (M.slot j)) (Rule.premise schema i)))
    (M.proof-type r q rules (Pattern.compile r (λ j → R.var (M.slot j)) (Rule.conclusion schema))))
method-beta : (r q : Nat) (rules : Fin k → Rule.Rule) (schema : Rule.Rule)
  → N.Beta (M.method r schema (family {n = n} r q rules)) (constructor-type r q rules schema)
method-beta r q rules schema = quantify-beta r (Rule.variables schema)
  (arrows-beta (Rule.premises schema) _ _ _ _
    (λ i → assertion-beta r q (Rule.variables schema) rules (Rule.premise schema i))
    (assertion-beta r q (Rule.variables schema) rules (Rule.conclusion schema)))
