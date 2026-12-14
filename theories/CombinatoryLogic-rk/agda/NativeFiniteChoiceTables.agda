{-# OPTIONS --cubical --safe --guardedness #-}
module NativeFiniteChoiceTables where

-- Actual original-PTS programs for arbitrary finite unary/binary tables.
-- Continuation fusion keeps all input/output choices at the SAME data rank.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeChurchChoice as C
import NativeFiniteChoicePrograms as Extract
import NativeFiniteChoiceNaturality as Natural
import NativeCatalogueTelescope as T
import NativeTelescopeFold as F
import BoundedReduction as R
private variable n m : Nat

unary-program : (r k l : Nat) → (Fin k → Fin l) → N.Term n
unary-program r k l f = R.lam (C.choice r k) (C.map r k l f (R.var fzero))
unary-type : (r k l : Nat) → N.Term n
unary-type r k l = R.pi (C.choice r k) (C.choice r l)
unary-rank : Nat → Nat → Nat → Nat
unary-rank r k l = max (suc (C.rank r k)) (C.rank r l)
unary-typed : (Γ : N.Context n) (r k l : Nat) (f : Fin k → Fin l)
  → N.Typ Γ (unary-program r k l f) (unary-type r k l)
unary-typed Γ r k l f = N.abstraction (C.choice-sorted Γ r k)
  (C.map-typed r k l f (subst (N.Typ (N.extend Γ (C.choice r k)) (R.var fzero))
    (C.choice-rename fsuc r k) (N.lookup-var fzero)))
unary-sorted : (Γ : N.Context n) (r k l : Nat)
  → N.Typ Γ (unary-type r k l) (R.U (unary-rank r k l))
unary-sorted Γ r k l = N.product (C.choice-sorted Γ r k)
  (C.choice-sorted (N.extend Γ (C.choice r k)) r l)
unary-beta : (r k l : Nat) (f : Fin k → Fin l) (c : N.Term n)
  → R.Steps (R.app (unary-program r k l f) c) (C.map r k l f c)
unary-beta r k l f c = subst (R.Steps _)
  (Natural.map-replace (R.single c) r k l f (R.var fzero)) (R.next R.beta R.done)
unary-selector-beta : (r k l : Nat) (f : Fin k → Fin l) (i : Fin k)
  → R.Steps (R.app (unary-program {n = n} r k l f) (C.selector r k i)) (C.selector r l (f i))
unary-selector-beta r k l f i = R.steps-trans (unary-beta r k l f (C.selector r k i))
  (Extract.unary-selector-beta r k l f i)

binary-body : (r k l q : Nat) → (Fin k → Fin l → Fin q)
  → N.Term n → N.Term n → N.Term (F.scope q (suc n))
binary-body r k l q f c d = C.eliminate k (C.raise (C.telescope r q) c)
  (F.last-type (C.branches r q (R.var fzero)))
  (λ i → C.eliminate l (C.raise (C.telescope r q) d)
    (F.last-type (C.branches r q (R.var fzero))) (λ j → C.argument q (f i j)))
binary : (r k l q : Nat) → (Fin k → Fin l → Fin q) → N.Term n → N.Term n → N.Term n
binary r k l q f c d = F.close (C.telescope r q) (binary-body r k l q f c d)
binary-typed : {Γ : N.Context n} {c d : N.Term n} (r k l q : Nat) (f : Fin k → Fin l → Fin q)
  → N.Typ Γ c (C.choice r k) → N.Typ Γ d (C.choice r l)
  → N.Typ Γ (binary r k l q f c d) (C.choice r q)
binary-typed {n = n} {Γ = Γ} {c} {d} r k l q f hc hd =
  subst (N.Typ Γ (binary r k l q f c d)) (C.telescope-type r q)
    (F.close-typed (C.telescope r q) (N.universe r , C.branches-typed r q (N.lookup-var fzero))
      (C.eliminate-typed r k _ (raised k c hc) carrier
        (λ i → C.eliminate-typed r l _ (raised l d hd) carrier
          (λ j → C.argument-typed (N.extend Γ (R.U r)) r q (R.var fzero) (f i j)))))
  where
  Ξ = F.last-context Γ (C.telescope r q)
  raised : (arity : Nat) (t : N.Term n) → N.Typ Γ t (C.choice r arity)
    → N.Typ Ξ (C.raise (C.telescope r q) t) (C.choice r arity)
  raised arity t ht = subst (N.Typ Ξ (C.raise (C.telescope r q) t))
    (C.raise-choice (C.telescope r q) r arity) (C.raise-typed (C.telescope r q) ht)
  carrier : N.Typ Ξ (F.last-type (C.branches r q (R.var fzero))) (R.U r)
  carrier = C.last-sorted (C.branches r q (R.var fzero)) (C.branches-typed r q (N.lookup-var fzero))

binary-selectors-beta : (r k l q : Nat) (f : Fin k → Fin l → Fin q) (i : Fin k) (j : Fin l)
  → R.Steps (binary {n = n} r k l q f (C.selector r k i) (C.selector r l j))
      (C.selector r q (f i j))
binary-selectors-beta r k l q f i j = Extract.close-steps (C.telescope r q)
  (R.steps-trans first second)
  where
  X = F.last-type (C.branches r q (R.var fzero))
  env = Extract.raise-environment (C.telescope r q)
  right = C.raise (C.telescope r q) (C.selector r l j)
  values = λ i → C.eliminate l right X (λ j → C.argument q (f i j))
  first : R.Steps (binary-body r k l q f (C.selector r k i) (C.selector r l j)) (values i)
  first = subst (λ c → R.Steps (C.eliminate k c X values) (values i))
    (sym (Extract.raise-as-replace (C.telescope r q) (C.selector r k i)))
    (C.selector-beta-sub r k i env X values)
  second : R.Steps (values i) (C.argument q (f i j))
  second = subst (λ d → R.Steps (C.eliminate l d X (λ j → C.argument q (f i j))) (C.argument q (f i j)))
    (sym (Extract.raise-as-replace (C.telescope r q) (C.selector r l j)))
    (C.selector-beta-sub r l j env X (λ j → C.argument q (f i j)))

binary-body-replace : (σ : Fin m → N.Term n) (r k l q : Nat) (f : Fin k → Fin l → Fin q)
  (c d : N.Term m) → R.replace (F.lift-all (suc q) σ) (binary-body r k l q f c d)
    ≡ binary-body r k l q f (R.replace σ c) (R.replace σ d)
binary-body-replace σ r k l q f c d = C.apply-replace τ k (R.app left X) values
  ∙ C.apply-cong k _ _ _ _ (cong₂ R.app (Natural.raised-replace σ r q c) (Natural.carrier-replace σ r q))
    (λ i → C.apply-replace τ l (R.app right X) (λ j → C.argument q (f i j))
      ∙ C.apply-cong l _ _ _ _ (cong₂ R.app (Natural.raised-replace σ r q d) (Natural.carrier-replace σ r q))
        (λ j → Natural.argument-replace (R.liftSubstitution σ) q (f i j)))
  where
  τ = F.lift-all (suc q) σ
  X = F.last-type (C.branches r q (R.var fzero))
  left = C.raise (C.telescope r q) c
  right = C.raise (C.telescope r q) d
  values = λ i → C.eliminate l right X (λ j → C.argument q (f i j))
binary-replace : (σ : Fin m → N.Term n) (r k l q : Nat) (f : Fin k → Fin l → Fin q) (c d : N.Term m)
  → R.replace σ (binary r k l q f c d) ≡ binary r k l q f (R.replace σ c) (R.replace σ d)
binary-replace σ r k l q f c d = sym (F.close-replace (C.telescope r q) (binary-body r k l q f c d) σ)
  ∙ cong₂ (λ ts body → F.close ts body) (Natural.telescope-replace σ r q)
    (binary-body-replace σ r k l q f c d)

binary-program : (r k l q : Nat) → (Fin k → Fin l → Fin q) → N.Term n
binary-program r k l q f = R.lam (C.choice r k) (R.lam (C.choice r l)
  (binary r k l q f (R.var (fsuc fzero)) (R.var fzero)))
binary-type : (r k l q : Nat) → N.Term n
binary-type r k l q = R.pi (C.choice r k) (R.pi (C.choice r l) (C.choice r q))
binary-rank : Nat → Nat → Nat → Nat → Nat
binary-rank r k l q = max (suc (C.rank r k)) (max (suc (C.rank r l)) (C.rank r q))
binary-program-typed : (Γ : N.Context n) (r k l q : Nat) (f : Fin k → Fin l → Fin q)
  → N.Typ Γ (binary-program r k l q f) (binary-type r k l q)
binary-program-typed Γ r k l q f = N.abstraction (C.choice-sorted Γ r k)
  (N.abstraction (C.choice-sorted (N.extend Γ (C.choice r k)) r l)
    (binary-typed r k l q f
      (subst (N.Typ Ξ (R.var (fsuc fzero)))
        (cong R.shift (C.choice-rename fsuc r k) ∙ C.choice-rename fsuc r k) (N.lookup-var (fsuc fzero)))
      (subst (N.Typ Ξ (R.var fzero)) (C.choice-rename fsuc r l) (N.lookup-var fzero))))
  where Ξ = N.extend (N.extend Γ (C.choice r k)) (C.choice r l)
binary-program-sorted : (Γ : N.Context n) (r k l q : Nat)
  → N.Typ Γ (binary-type r k l q) (R.U (binary-rank r k l q))
binary-program-sorted Γ r k l q = N.product (C.choice-sorted Γ r k)
  (N.product (C.choice-sorted (N.extend Γ (C.choice r k)) r l)
    (C.choice-sorted (N.extend (N.extend Γ (C.choice r k)) (C.choice r l)) r q))
binary-program-beta : (r k l q : Nat) (f : Fin k → Fin l → Fin q) (c d : N.Term n)
  → R.Steps (R.app (R.app (binary-program r k l q f) c) d) (binary r k l q f c d)
binary-program-beta r k l q f c d = R.steps-trans (R.steps-app first R.done)
  (subst (R.Steps _) (binary-replace (R.single d) r k l q f (R.shift c) (R.var fzero)
    ∙ cong (λ x → binary r k l q f x d) (Algebra.substitute-shift c d)) (R.next R.beta R.done))
  where
  first : R.Steps (R.app (binary-program r k l q f) c)
    (R.lam (C.choice r l) (binary r k l q f (R.shift c) (R.var fzero)))
  first = subst (R.Steps _)
    (cong₂ R.lam (C.choice-replace (R.single c) r l)
      (binary-replace (R.liftSubstitution (R.single c)) r k l q f (R.var (fsuc fzero)) (R.var fzero)))
    (R.next R.beta R.done)
binary-program-selectors : (r k l q : Nat) (f : Fin k → Fin l → Fin q) (i : Fin k) (j : Fin l)
  → R.Steps (R.app (R.app (binary-program {n = n} r k l q f) (C.selector r k i)) (C.selector r l j))
      (C.selector r q (f i j))
binary-program-selectors r k l q f i j = R.steps-trans
  (binary-program-beta r k l q f (C.selector r k i) (C.selector r l j))
  (binary-selectors-beta r k l q f i j)

unary-call-typed : {Γ : N.Context n} {c : N.Term n} (r k l : Nat) (f : Fin k → Fin l)
  → N.Typ Γ c (C.choice r k)
  → N.Typ Γ (R.app (unary-program r k l f) c) (C.choice r l)
unary-call-typed {Γ = Γ} {c} r k l f hc = subst (N.Typ Γ _)
  (C.choice-replace (R.single c) r l) (N.application (unary-typed Γ r k l f) hc)
binary-call-typed : {Γ : N.Context n} {c d : N.Term n} (r k l q : Nat) (f : Fin k → Fin l → Fin q)
  → N.Typ Γ c (C.choice r k) → N.Typ Γ d (C.choice r l)
  → N.Typ Γ (R.app (R.app (binary-program r k l q f) c) d) (C.choice r q)
binary-call-typed {Γ = Γ} {c} {d} r k l q f hc hd = subst (N.Typ Γ _)
  (C.choice-replace (R.single d) r q)
  (N.application (subst (N.Typ Γ (R.app (binary-program r k l q f) c))
    (cong₂ R.pi (C.choice-replace (R.single c) r l)
      (C.choice-replace (R.liftSubstitution (R.single c)) r q))
    (N.application (binary-program-typed Γ r k l q f) hc)) hd)

-- General observation/extraction law, valid for arbitrary native choices.
-- It is a forward computation theorem; selector canonicality is not used.
binary-eliminate-beta : (r k l q : Nat) (f : Fin k → Fin l → Fin q)
  (c d : N.Term m) (σ : Fin m → N.Term n) (X : N.Term n) (xs : Fin q → N.Term n)
  → R.Steps (C.eliminate q (R.replace σ (binary r k l q f c d)) X xs)
      (C.eliminate k (R.replace σ c) X
        (λ i → C.eliminate l (R.replace σ d) X (λ j → xs (f i j))))
binary-eliminate-beta r k l q f c d σ X xs = subst (R.Steps _) result
  (F.fold-beta (C.telescope r q) (binary-body r k l q f c d) σ (λ i → R.caseFin i X xs))
  where
  fill = F.filled (C.telescope r q) σ (λ i → R.caseFin i X xs)
  Y = F.last-type (C.branches r q (R.var fzero))
  left = C.raise (C.telescope r q) c
  right = C.raise (C.telescope r q) d
  carrier : R.replace fill Y ≡ X
  carrier = cong (R.replace fill) (C.last-exact r q (R.var fzero))
    ∙ C.filled-raise (C.branches r q (R.var fzero)) (T.plug σ X) xs (R.var fzero)
  result : R.replace fill (binary-body r k l q f c d)
    ≡ C.eliminate k (R.replace σ c) X
      (λ i → C.eliminate l (R.replace σ d) X (λ j → xs (f i j)))
  result = C.apply-replace fill k (R.app left Y)
      (λ i → C.eliminate l right Y (λ j → C.argument q (f i j)))
    ∙ C.apply-cong k _ _ _ _
      (cong₂ R.app (C.filled-raise (C.telescope r q) σ (λ i → R.caseFin i X xs) c) carrier)
      (λ i → C.apply-replace fill l (R.app right Y) (λ j → C.argument q (f i j))
        ∙ C.apply-cong l _ _ _ _
          (cong₂ R.app (C.filled-raise (C.telescope r q) σ (λ i → R.caseFin i X xs) d) carrier)
          (λ j → C.filled-argument r q (R.var fzero) (T.plug σ X) xs (f i j)))
binary-extract-beta : (r k l q : Nat) (f : Fin k → Fin l → Fin q)
  (c d X : N.Term n) (xs : Fin q → N.Term n)
  → R.Steps (Extract.extract r q X xs (binary r k l q f c d))
      (Extract.extract r k X (λ i → Extract.extract r l X (λ j → xs (f i j)) d) c)
binary-extract-beta r k l q f c d X xs = subst (λ z → R.Steps (fst z) (snd z))
  (λ i → C.eliminate q (Algebra.replace-id (binary r k l q f c d) i) X xs ,
    C.eliminate k (Algebra.replace-id c i) X
      (λ j → C.eliminate l (Algebra.replace-id d i) X (λ z → xs (f j z))))
  (binary-eliminate-beta r k l q f c d R.var X xs)
