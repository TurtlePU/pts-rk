{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRuleFold where

-- Dependent elimination of ANY native inhabitant of the indexed Church family,
-- together with the original beta computation of the constructed inhabitants.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as Rule
import CombinatoryDataTree as Data
import NativeChurchRuleMethods as M
import NativeChurchRuleApplication as Apply
import NativeChurchRuleNaturality as Natural
import NativeChurchRuleQuotation as Quote
import NativeCatalogueTelescope as T
import NativeTelescopeFold as Fold
import NativeTyping as N
import NativeAlgebra as A
import BoundedReduction as R
private variable n m k : Nat

fold : (k : Nat) → N.Term n → N.Term n → (Fin k → N.Term n) → N.Term n
fold k f P methods = Apply.premises k (R.app f P) methods

specialized : (r : Nat) (rules : Fin k → Rule.Rule) (J P : N.Term n)
  → R.substitute
      (M.arrows k (λ i → M.method r (rules i) (R.var fzero)) (R.app (R.var fzero) (R.shift J))) P
    ≡ M.arrows k (λ i → M.method r (rules i) P) (R.app P J)
specialized {k = k} r rules J P = Apply.arrows-replace (R.single P) k
  (λ i → M.method r (rules i) (R.var fzero)) (R.app (R.var fzero) (R.shift J))
  ∙ cong₂ (M.arrows k) (funExt (λ i → Natural.method-sub (R.single P) r (rules i) (R.var fzero)))
      (cong (R.app P) (A.substitute-shift J P))

typed : {Γ : N.Context n} {f P J : N.Term n} (r q : Nat)
  (rules : Fin k → Rule.Rule) (methods : Fin k → N.Term n)
  → N.Typ Γ f (M.proof-type r q rules J) → N.Typ Γ P (M.predicate r q)
  → ((i : Fin k) → N.Typ Γ (methods i) (M.method r (rules i) P))
  → N.Typ Γ (fold k f P methods) (R.app P J)
typed {k = k} {Γ = Γ} {P = P} {J} r q rules methods hf hP hs = Apply.premises-typed k
  (λ i → M.method r (rules i) P) methods
  (subst (N.Typ Γ _) (specialized r rules J P) (N.application hf hP)) hs

private
  run : (k : Nat) (f : N.Term n) (xs : Fin k → N.Term n)
    → Apply.premises k f xs ≡ T.run-tuple k f xs
  run zero f xs = refl
  run (suc k) f xs = run k (R.app f (xs fzero)) (λ i → xs (fsuc i))

  arguments : N.Term n → (Fin k → N.Term n) → Fin (suc k) → N.Term n
  arguments P methods i = R.caseFin i P methods

beta : {m n k : Nat} (r q : Nat) (rules : Fin k → Rule.Rule) {J : Data.Tree}
  (d : Rule.Derivation rules J) (σ : Fin m → N.Term n) (P : N.Term n) (methods : Fin k → N.Term n)
  → R.Steps (fold k (R.replace σ (Quote.Construction.program r q rules J d)) P methods)
      (R.replace (Fold.filled (Quote.Construction.telescope r q rules J) σ (arguments P methods))
        (Quote.Construction.body r q rules J d))
beta {m = m} {k = k} r q rules {J} d σ P methods =
  let ts = Quote.Construction.telescope r q rules J {n = m}
      b = Quote.Construction.body r q rules J {n = m} d
      target = R.replace (Fold.filled ts σ (arguments P methods)) b
  in subst (λ t → R.Steps t target)
    (sym (run k (R.app (R.replace σ (Quote.Construction.program r q rules J {n = m} d)) P) methods))
    (Fold.fold-beta ts b σ (arguments P methods))
