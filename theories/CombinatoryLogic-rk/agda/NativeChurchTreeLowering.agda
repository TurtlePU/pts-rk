{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchTreeLowering where

-- Explicit rank lowering on arbitrary native Church-tree inhabitants.
-- The function state has a fixed rank computed from the desired output.
-- Node/leaf laws are forward beta for arbitrary children; no no-junk or
-- equality of arbitrary Church functions is assumed.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryDataTree as D
import NativeTyping as N
import NativeChurchTree as T
import NativeChurchTreeConstructors as C
import NativeChurchTreeNaturality as Natural
import NativeLeibniz as L
import NativeAlgebra as Algebra
import NativeCatalogueTelescope as Tel
import NativeTelescopeFold as Fold
import CatalogueStages as St
import BoundedReduction as R
private variable n m : Nat

state : Nat → N.Term n
state r = L.arrow (T.code-type r) (T.code-type r)
input-rank : Nat → Nat
input-rank r = max (suc (T.code-rank r)) (T.code-rank r)
state-sorted : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (state r) (R.U (input-rank r))
state-sorted Γ r = L.arrow-sorted (T.code-sorted Γ r) (T.code-sorted Γ r)
zero-state : Nat → N.Term n
zero-state r = R.lam (T.code-type r) (T.encode r D.leaf)
zero-state-typed : (Γ : N.Context n) (r : Nat) → N.Typ Γ (zero-state r) (state r)
zero-state-typed Γ r = N.abstraction (T.code-sorted Γ r)
  (T.encode-typed (N.extend Γ (T.code-type r)) r D.leaf)

step-body : Nat → N.Term n → N.Term n → N.Term n → N.Term n
step-body r left right k = C.node r (R.app left k) (R.app right k)
step-body-typed : {Γ : N.Context n} {left right k : N.Term n} (r : Nat)
  → N.Typ Γ left (state r) → N.Typ Γ right (state r) → N.Typ Γ k (T.code-type r)
  → N.Typ Γ (step-body r left right k) (T.code-type r)
step-body-typed r hl hr hk = C.node-typed r (L.arrow-apply hl hk) (L.arrow-apply hr hk)
step-state : Nat → N.Term n
step-state r = R.lam (state r) (R.lam (state r) (R.lam (T.code-type r)
  (step-body r (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero))))
step-state-typed : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (step-state r) (T.branch (state r))
step-state-typed Γ r = N.abstraction (state-sorted Γ r)
  (N.abstraction (state-sorted (N.extend Γ (state r)) r)
    (N.abstraction (T.code-sorted (N.extend (N.extend Γ (state r)) (state r)) r)
      (step-body-typed r (N.lookup-var (fsuc (fsuc fzero)))
        (N.lookup-var (fsuc fzero)) (N.lookup-var fzero))))

lower : Nat → N.Term n → N.Term n
lower r t = R.app (T.fold t (state r) (zero-state r) (step-state r)) (T.encode r D.leaf)
lower-typed : {Γ : N.Context n} {t : N.Term n} (r : Nat)
  → N.Typ Γ t (T.code-type (input-rank r)) → N.Typ Γ (lower r t) (T.code-type r)
lower-typed {Γ = Γ} r ht = L.arrow-apply
  (T.fold-typed (input-rank r) ht (state-sorted Γ r)
    (zero-state-typed Γ r) (step-state-typed Γ r)) (T.encode-typed Γ r D.leaf)
program : Nat → N.Term n
program r = R.lam (T.code-type (input-rank r)) (lower r (R.var fzero))
program-typed : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (program r) (L.arrow (T.code-type (input-rank r)) (T.code-type r))
program-typed Γ r = N.abstraction (T.code-sorted Γ (input-rank r))
  (lower-typed r (N.lookup-var fzero))

step-telescope : (r : Nat) → Tel.Telescope n
  (input-rank r St.∷ input-rank r St.∷ T.code-rank r St.∷ St.[]) (T.code-rank r)
step-telescope r = Tel.bind (state r) (Tel.bind (state r) (Tel.bind (T.code-type r) (Tel.end (T.code-type r))))
step-arguments : (left right k : N.Term n) → Fin 3 → N.Term n
step-arguments left right k i = St.fin-cases (λ _ → N.Term _) i left
  (λ j → St.fin-cases (λ _ → N.Term _) j right (λ _ → k))
step-body-replace : (σ : Fin m → N.Term n) (r : Nat) (left right k : N.Term m)
  → R.replace σ (step-body r left right k)
    ≡ step-body r (R.replace σ left) (R.replace σ right) (R.replace σ k)
step-body-replace σ r left right k = Natural.node-replace σ r (R.app left k) (R.app right k)
step-beta : (r : Nat) (left right k : N.Term n)
  → R.Steps (R.app (R.app (R.app (step-state r) left) right) k) (step-body r left right k)
step-beta r left right k = subst (λ endpoints → R.Steps (fst endpoints) (snd endpoints))
  (λ i → R.app (R.app (R.app (Algebra.replace-id (step-state r) i) left) right) k ,
    step-body-replace (Fold.filled (step-telescope r) R.var (step-arguments left right k)) r
      (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero) i)
  (Fold.fold-beta (step-telescope r)
    (step-body r (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero)) R.var
    (step-arguments left right k))

leaf-beta : (r : Nat)
  → R.Steps (lower r (T.encode {n = n} (input-rank r) D.leaf)) (T.encode r D.leaf)
leaf-beta r = R.steps-trans
  (R.steps-app (T.fold-beta (input-rank r) D.leaf (state r) (zero-state r) (step-state r)) R.done)
  (subst (R.Steps _) (Natural.encode-replace (R.single (T.encode r D.leaf)) r D.leaf)
    (R.next R.beta R.done))
node-beta : (r : Nat) (left right : N.Term n)
  → R.Steps (lower r (C.node (input-rank r) left right))
      (C.node r (lower r left) (lower r right))
node-beta r left right = R.steps-trans
  (R.steps-app (C.fold-node-beta (input-rank r) left right (state r) (zero-state r) (step-state r)) R.done)
  (step-beta r (T.fold left (state r) (zero-state r) (step-state r))
    (T.fold right (state r) (zero-state r) (step-state r)) (T.encode r D.leaf))

zero-state-replace : (σ : Fin m → N.Term n) (r : Nat) → R.replace σ (zero-state r) ≡ zero-state r
zero-state-replace σ r = cong (R.lam (T.code-type r))
  (Natural.encode-replace (R.liftSubstitution σ) r D.leaf)
step-state-replace : (σ : Fin m → N.Term n) (r : Nat) → R.replace σ (step-state r) ≡ step-state r
step-state-replace σ r = cong (R.lam (state r)) (cong (R.lam (state r))
  (cong (R.lam (T.code-type r))
    (step-body-replace (R.liftSubstitution (R.liftSubstitution (R.liftSubstitution σ))) r
      (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero))))
replace : (σ : Fin m → N.Term n) (r : Nat) (t : N.Term m)
  → R.replace σ (lower r t) ≡ lower r (R.replace σ t)
replace σ r t i = R.app
  (T.fold (R.replace σ t) (state r) (zero-state-replace σ r i) (step-state-replace σ r i))
  (Natural.encode-replace σ r D.leaf i)
rename : (ρ : Fin m → Fin n) (r : Nat) (t : N.Term m)
  → R.rename ρ (lower r t) ≡ lower r (R.rename ρ t)
rename ρ r t = sym (Algebra.replace-renaming ρ (lower r t))
  ∙ replace (λ i → R.var (ρ i)) r t ∙ cong (lower r) (Algebra.replace-renaming ρ t)
program-beta : (r : Nat) (t : N.Term n) → R.Steps (R.app (program r) t) (lower r t)
program-beta r t = subst (R.Steps _) (replace (R.single t) r (R.var fzero)) (R.next R.beta R.done)

import NativeConfluence as Confluence
import ChurchRuleSyntax as Rule
import NativeChurchPatterns as Pattern

congruence : (r : Nat) {t u : N.Term n} → N.Beta t u → N.Beta (lower r t) (lower r u)
congruence r p = Algebra.beta-app
  (Algebra.beta-app (Algebra.beta-app (Algebra.beta-app p N.beta-refl) N.beta-refl) N.beta-refl) N.beta-refl

pattern-beta : ∀ {k} (r : Nat) (σ : Fin k → N.Term n) (p : Rule.Pattern k)
  → N.Beta (lower r (Pattern.compile (input-rank r) σ p))
      (Pattern.compile r (λ i → lower r (σ i)) p)
pattern-beta r σ (Rule.free i) = N.beta-refl
pattern-beta r σ Rule.leaf = Confluence.steps-beta (leaf-beta r)
pattern-beta r σ (Rule.node l t) = N.beta-trans
  (Confluence.steps-beta (node-beta r (Pattern.compile (input-rank r) σ l) (Pattern.compile (input-rank r) σ t)))
  (Natural.node-beta r (pattern-beta r σ l) (pattern-beta r σ t))

encoded-beta : (r : Nat) (t : D.Tree)
  → N.Beta (lower r (T.encode {n = n} (input-rank r) t)) (T.encode r t)
encoded-beta r D.leaf = Confluence.steps-beta (leaf-beta r)
encoded-beta r (D.node l t) = N.beta-trans
  (congruence r (N.beta-sym (Confluence.steps-beta (Natural.node-encoded-beta (input-rank r) l t))))
  (N.beta-trans (Confluence.steps-beta (node-beta r (T.encode (input-rank r) l) (T.encode (input-rank r) t)))
    (N.beta-trans (Natural.node-beta r (encoded-beta r l) (encoded-beta r t))
      (Confluence.steps-beta (Natural.node-encoded-beta r l t))))
