{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchPatterns where

open import PTSPrelude
open import FiniteSyntax using (Fin)
import ChurchRuleSyntax as P
import CombinatoryDataTree as D
import NativeChurchTree as T
import NativeChurchTreeConstructors as C
import NativeChurchTreeNaturality as Natural
import NativeTyping as N
import NativeConfluence as Confluence
import BoundedReduction as R
private variable n m k : Nat

compile : Nat → (Fin k → N.Term n) → P.Pattern k → N.Term n
compile r σ (P.free i) = σ i
compile r σ P.leaf = T.encode r D.leaf
compile r σ (P.node l t) = C.node r (compile r σ l) (compile r σ t)

typed : {Γ : N.Context n} (r : Nat) (σ : Fin k → N.Term n)
  → ((i : Fin k) → N.Typ Γ (σ i) (T.code-type r))
  → (p : P.Pattern k) → N.Typ Γ (compile r σ p) (T.code-type r)
typed r σ h (P.free i) = h i
typed {Γ = Γ} r σ h P.leaf = T.encode-typed Γ r D.leaf
typed r σ h (P.node l t) = C.node-typed r (typed r σ h l) (typed r σ h t)

substitution : (τ : Fin m → N.Term n) (r : Nat) (σ : Fin k → N.Term m) (p : P.Pattern k)
  → R.replace τ (compile r σ p) ≡ compile r (λ i → R.replace τ (σ i)) p
substitution τ r σ (P.free i) = refl
substitution τ r σ P.leaf = Natural.encode-replace τ r D.leaf
substitution τ r σ (P.node l t) = Natural.node-replace τ r (compile r σ l) (compile r σ t)
  ∙ cong₂ (C.node r) (substitution τ r σ l) (substitution τ r σ t)

literal-beta : (r : Nat) (σ : Fin k → D.Tree) (p : P.Pattern k)
  → N.Beta (compile {n = n} r (λ i → T.encode r (σ i)) p) (T.encode r (P.value σ p))
literal-beta r σ (P.free i) = N.beta-refl
literal-beta r σ P.leaf = N.beta-refl
literal-beta r σ (P.node l t) = N.beta-trans (Natural.node-beta r (literal-beta r σ l) (literal-beta r σ t))
  (Confluence.steps-beta (Natural.node-encoded-beta r (P.value σ l) (P.value σ t)))
