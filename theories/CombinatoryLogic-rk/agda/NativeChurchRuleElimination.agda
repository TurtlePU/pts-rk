{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRuleElimination where

-- A rule derivation is compiled to an actual original-PTS term. Its free
-- constructor methods are ordinary native variables or supplied terms.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import ChurchRuleSyntax as Rule
import CombinatoryDataTree as Data
import NativeChurchRuleMethods as Method
import NativeChurchRuleApplication as Apply
import NativeChurchPatterns as Pattern
import NativeChurchTree as Tree
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R
private variable n k : Nat

derive : (r : Nat) (rules : Fin k → Rule.Rule) (methods : Fin k → N.Term n)
  {J : Data.Tree} → Rule.Derivation rules J → N.Term n
derive r rules methods (Rule.apply i σ ds) = Apply.premises (Rule.premises (rules i))
  (Apply.parameters (Rule.variables (rules i)) (methods i) (λ j → Tree.encode r (σ j)))
  (λ j → derive r rules methods (ds j))

typed : {Γ : N.Context n} {P : N.Term n} (r q : Nat)
  (rules : Fin k → Rule.Rule) (methods : Fin k → N.Term n)
  → N.Typ Γ P (Method.predicate r q)
  → ((i : Fin k) → N.Typ Γ (methods i) (Method.method r (rules i) P))
  → {J : Data.Tree} (d : Rule.Derivation rules J)
  → N.Typ Γ (derive r rules methods d) (R.app P (Tree.encode r J))
typed {Γ = Γ} {P} r q rules methods hP hs (Rule.apply i σ ds) = N.conversion
  (Apply.premises-typed (Rule.premises (rules i))
    (λ j → R.app P (Pattern.compile r (λ z → Tree.encode r (σ z)) (Rule.premise (rules i) j)))
    (λ j → derive r rules methods (ds j))
    (Apply.method-applied r (rules i) (λ z → Tree.encode r (σ z)) (hs i)
      (λ z → Tree.encode-typed Γ r (σ z)))
    (λ j → N.conversion (typed r q rules methods hP hs (ds j))
      (L.arrow-apply hP (Pattern.typed r (λ z → Tree.encode r (σ z))
        (λ z → Tree.encode-typed Γ r (σ z)) (Rule.premise (rules i) j)))
      (A.beta-app N.beta-refl (N.beta-sym (Pattern.literal-beta r σ (Rule.premise (rules i) j))))))
  (L.arrow-apply hP (Tree.encode-typed Γ r (Rule.value σ (Rule.conclusion (rules i)))))
  (A.beta-app N.beta-refl (Pattern.literal-beta r σ (Rule.conclusion (rules i))))
