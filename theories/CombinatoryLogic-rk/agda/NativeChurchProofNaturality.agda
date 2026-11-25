{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchProofNaturality where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero)
import ChurchRuleSyntax as Rule
import NativeChurchRuleMethods as M
import NativeChurchRuleNaturality as Natural
import NativeChurchRuleApplication as Apply
import NativeTyping as N
import NativeAlgebra as A
import BoundedReduction as R
private variable m n k : Nat

rename : (ρ : Fin m → Fin n) (r q : Nat) (rules : Fin k → Rule.Rule) (J : N.Term m)
  → R.rename ρ (M.proof-type r q rules J) ≡ M.proof-type r q rules (R.rename ρ J)
rename {k = k} ρ r q rules J = cong (R.pi (M.predicate r q))
  (Natural.arrows (R.liftRenaming ρ) k (λ i → M.method r (rules i) (R.var fzero)) (R.app (R.var fzero) (R.shift J))
    ∙ cong₂ (M.arrows k)
        (funExt (λ i → Natural.method (R.liftRenaming ρ) r (rules i) (R.var fzero)))
        (cong (R.app (R.var fzero)) (A.rename-shift ρ J)))

replace : (σ : Fin m → N.Term n) (r q : Nat) (rules : Fin k → Rule.Rule) (J : N.Term m)
  → R.replace σ (M.proof-type r q rules J) ≡ M.proof-type r q rules (R.replace σ J)
replace {k = k} σ r q rules J = cong (R.pi (M.predicate r q))
  (Apply.arrows-replace (R.liftSubstitution σ) k (λ i → M.method r (rules i) (R.var fzero)) (R.app (R.var fzero) (R.shift J))
    ∙ cong₂ (M.arrows k)
        (funExt (λ i → Natural.method-sub (R.liftSubstitution σ) r (rules i) (R.var fzero)))
        (cong (R.app (R.var fzero)) (A.replace-shift σ J)))
