{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRuleConstructors where

-- Uniform native constructors for the indexed Church family. Premise proofs
-- are arbitrary native inhabitants; no meta-level derivation is inspected.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
import ChurchRuleSyntax as Rule
import NativeChurchPatterns as Pattern
import NativeChurchRuleMethods as Method
import NativeChurchRuleNaturality as Natural
import NativeChurchProofNaturality as ProofNatural
import NativeChurchRuleApplication as Apply
import NativeChurchRuleFold as Fold
import NativeChurchIndexedClosure as Closure
import NativeChurchTree as Tree
import NativeArrowTelescope as Arrows
import NativeTelescopeFold as Telescope
import NativeTyping as N
import BoundedReduction as R
private variable n k : Nat

module Constructor (r q : Nat) (rules : Fin k → Rule.Rule) (i : Fin k)
  (xs : Fin (Rule.variables (rules i)) → N.Term n)
  (ps : Fin (Rule.premises (rules i)) → N.Term n) where
  schema : Rule.Rule
  schema = rules i
  index : N.Term n
  index = Pattern.compile r xs (Rule.conclusion schema)
  module C = Closure.Construction r q rules index

  parameters : Fin (Rule.variables schema) → N.Term (Telescope.scope k (suc n))
  parameters = λ j → C.lift (xs j)
  lifted-proofs : Fin (Rule.premises schema) → N.Term (Telescope.scope k (suc n))
  lifted-proofs = λ j → C.lift (ps j)
  premise-values : Fin (Rule.premises schema) → N.Term (Telescope.scope k (suc n))
  premise-values = λ j → Fold.fold k (lifted-proofs j) C.predicate C.handlers
  body : N.Term (Telescope.scope k (suc n))
  body = Apply.premises (Rule.premises schema)
    (Apply.parameters (Rule.variables schema) (C.handlers i) parameters) premise-values
  construct : N.Term n
  construct = C.close body

  pattern-lift : (p : Rule.Pattern (Rule.variables schema))
    → C.lift (Pattern.compile r xs p) ≡ Pattern.compile r parameters p
  pattern-lift p = cong (R.rename (Arrows.raise k)) (Natural.pattern-rename fsuc r xs p)
    ∙ Natural.pattern-rename (Arrows.raise k) r (λ j → R.shift (xs j)) p
  proof-lift : (J : N.Term n)
    → C.lift (Method.proof-type r q rules J) ≡ Method.proof-type r q rules (C.lift J)
  proof-lift J = cong (R.rename (Arrows.raise k)) (ProofNatural.rename fsuc r q rules J)
    ∙ ProofNatural.rename (Arrows.raise k) r q rules (R.shift J)

  typed : {Γ : N.Context n}
    → ((j : Fin (Rule.variables schema)) → N.Typ Γ (xs j) (Tree.code-type r))
    → ((j : Fin (Rule.premises schema)) → N.Typ Γ (ps j)
        (Method.proof-type r q rules (Pattern.compile r xs (Rule.premise schema j))))
    → N.Typ Γ construct (Method.proof-type r q rules index)
  typed {Γ} hx hp = C.close-typed (Pattern.typed r xs hx (Rule.conclusion schema))
    (subst (N.Typ (C.context Γ) body) (cong (R.app C.predicate) (sym (pattern-lift (Rule.conclusion schema))))
      (Apply.premises-typed (Rule.premises schema)
        (λ j → R.app C.predicate (Pattern.compile r parameters (Rule.premise schema j))) premise-values
        (Apply.method-applied r schema parameters (C.handlers-typed Γ i) (λ j → C.lift-typed (hx j)))
        (λ j → Fold.typed r q rules C.handlers
          (subst (N.Typ (C.context Γ) (lifted-proofs j))
            (proof-lift (Pattern.compile r xs (Rule.premise schema j))
              ∙ cong (Method.proof-type r q rules) (pattern-lift (Rule.premise schema j)))
            (C.lift-typed (hp j)))
          (C.predicate-typed Γ) (C.handlers-typed Γ))))
