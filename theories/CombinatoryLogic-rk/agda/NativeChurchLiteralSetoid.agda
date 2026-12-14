{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchLiteralSetoid where

-- A native setoid on the tree carrier: its relation is the indexed Church
-- equality family, and its three equivalence operations are actual terms.
-- This is setoid equality, not definitional equality of tree inhabitants.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as Rule
import ChurchRuleExtension as Extension
open import ChurchRuleNotation using (v0; v1)
import CombinatoryEqualityRules as Equality
import CombinatoryHeadRules as Rules
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; one; two)
open import CombinatoryReadbackRules using (three)
import NativeChurchPatterns as Pattern
import NativeChurchTree as Tree
import NativeChurchRuleMethods as Method
import NativeChurchRuleConstructors as Constructors
import NativeChurchConstructorMethods as Methods
import NativeChurchProofFamily as Family
import NativeTyping as N
import BoundedReduction as R
private variable n : Nat

equation-pattern : Rule.Pattern 2
equation-pattern = Equality.equal v0 v1
index : (r : Nat) → N.Term n → N.Term n → N.Term n
index r t u = Pattern.compile r (lookup (t ∷ u ∷ [])) equation-pattern
relation : (r q : Nat) → N.Term n → N.Term n → N.Term n
relation r q t u = Method.proof-type r q Rules.rules (index r t u)
relation-sorted : {Γ : N.Context n} (r q : Nat) {t u : N.Term n}
  → N.Typ Γ t (Tree.code-type r) → N.Typ Γ u (Tree.code-type r)
  → N.Typ Γ (relation r q t u) (R.U (Method.proof-rank r q Rules.rules))
relation-sorted r q {t = t} {u = u} ht hu = Method.proof-sorted r q Rules.rules
  (Pattern.typed r (lookup (t ∷ u ∷ [])) (two ht hu) equation-pattern)

reflexivity-index symmetry-index transitivity-index : Fin 67
reflexivity-index = Extension.right 23 fzero
symmetry-index = Extension.right 23 (fsuc fzero)
transitivity-index = Extension.right 23 (fsuc (fsuc fzero))

reflexivity : (r q : Nat) → N.Term n → N.Term n
reflexivity r q t = Constructors.Constructor.construct r q Rules.rules reflexivity-index (lookup (t ∷ [])) (λ ())
reflexivity-typed : {Γ : N.Context n} (r q : Nat) {t : N.Term n}
  → N.Typ Γ t (Tree.code-type r) → N.Typ Γ (reflexivity r q t) (relation r q t t)
reflexivity-typed r q {t = t} ht = Constructors.Constructor.typed r q Rules.rules reflexivity-index (lookup (t ∷ [])) (λ ()) (one ht) (λ ())

symmetry : (r q : Nat) → N.Term n → N.Term n → N.Term n → N.Term n
symmetry r q t u e = Constructors.Constructor.construct r q Rules.rules symmetry-index (lookup (t ∷ u ∷ [])) (lookup (e ∷ []))
symmetry-typed : {Γ : N.Context n} (r q : Nat) {t u e : N.Term n}
  → N.Typ Γ t (Tree.code-type r) → N.Typ Γ u (Tree.code-type r)
  → N.Typ Γ e (relation r q t u)
  → N.Typ Γ (symmetry r q t u e) (relation r q u t)
symmetry-typed r q {t = t} {u = u} {e = e} ht hu he = Constructors.Constructor.typed r q Rules.rules symmetry-index (lookup (t ∷ u ∷ [])) (lookup (e ∷ [])) (two ht hu) (one he)

transitivity : (r q : Nat) → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
transitivity r q t u v e f = Constructors.Constructor.construct r q Rules.rules transitivity-index
  (lookup (t ∷ u ∷ v ∷ [])) (lookup (e ∷ f ∷ []))
transitivity-typed : {Γ : N.Context n} (r q : Nat) {t u v e f : N.Term n}
  → N.Typ Γ t (Tree.code-type r) → N.Typ Γ u (Tree.code-type r) → N.Typ Γ v (Tree.code-type r)
  → N.Typ Γ e (relation r q t u) → N.Typ Γ f (relation r q u v)
  → N.Typ Γ (transitivity r q t u v e f) (relation r q t v)
transitivity-typed r q {t = t} {u = u} {v = v} {e = e} {f = f} ht hu hv he hf = Constructors.Constructor.typed r q Rules.rules transitivity-index (lookup (t ∷ u ∷ v ∷ [])) (lookup (e ∷ f ∷ []))
  (three ht hu hv) (two he hf)

-- Closed constructor methods internalize the same operations over all inputs.
closed-method : (r q : Nat) → Fin 67 → N.Term n
closed-method r q i = Methods.Construction.construct r q Rules.rules i
closed-method-typed : (Γ : N.Context n) (r q : Nat) (i : Fin 67)
  → N.Typ Γ (closed-method r q i) (Family.constructor-type r q Rules.rules (Rules.rules i))
closed-method-typed Γ r q i = Methods.Construction.typed-constructor r q Rules.rules i Γ
