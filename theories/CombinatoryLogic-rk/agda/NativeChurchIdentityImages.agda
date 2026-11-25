{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchIdentityImages where

-- A genuine native program computing the finite identity-image list from
-- the encoded context.  The input rank is the sorted rank of the finite
-- fold state, not the output rank; no same-rank recursion or cumulativity.
-- This is the DATA part of identity substitution.  Its indexed Sub
-- certificate transformer is a separate obligation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryDataTree as D
import NativeTyping as N
import NativeChurchTree as T
import NativeChurchTreeConstructors as C
import NativeChurchTreeNaturality as Natural
import NativeLeibniz as L
import NativeAlgebra as Algebra
import NativeSubstitution as Sub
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

successor : Nat → N.Term n → N.Term n
successor r k = C.node r (T.encode r D.leaf) k
variable-code : Nat → N.Term n → N.Term n
variable-code r k = C.node r (T.encode r (D.number 2)) (C.node r k (T.encode r D.leaf))
step-body : Nat → N.Term n → N.Term n → N.Term n
step-body r tail k = C.node r (variable-code r k) (R.app tail (successor r k))

successor-typed : {Γ : N.Context n} {k : N.Term n} (r : Nat)
  → N.Typ Γ k (T.code-type r) → N.Typ Γ (successor r k) (T.code-type r)
successor-typed {Γ = Γ} r hk = C.node-typed r (T.encode-typed Γ r D.leaf) hk
variable-code-typed : {Γ : N.Context n} {k : N.Term n} (r : Nat)
  → N.Typ Γ k (T.code-type r) → N.Typ Γ (variable-code r k) (T.code-type r)
variable-code-typed {Γ = Γ} r hk = C.node-typed r (T.encode-typed Γ r (D.number 2))
  (C.node-typed r hk (T.encode-typed Γ r D.leaf))
step-body-typed : {Γ : N.Context n} {tail k : N.Term n} (r : Nat)
  → N.Typ Γ tail (state r) → N.Typ Γ k (T.code-type r)
  → N.Typ Γ (step-body r tail k) (T.code-type r)
step-body-typed r ht hk = C.node-typed r (variable-code-typed r hk)
  (L.arrow-apply ht (successor-typed r hk))

zero-state : Nat → N.Term n
zero-state r = R.lam (T.code-type r) (T.encode r D.leaf)
zero-state-typed : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (zero-state r) (state r)
zero-state-typed Γ r = N.abstraction (T.code-sorted Γ r)
  (T.encode-typed (N.extend Γ (T.code-type r)) r D.leaf)

step-state : Nat → N.Term n
step-state r = R.lam (state r) (R.lam (state r)
  (R.lam (T.code-type r) (step-body r (R.var (fsuc fzero)) (R.var fzero))))
step-state-typed : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (step-state r) (T.branch (state r))
step-state-typed Γ r = N.abstraction (state-sorted Γ r)
  (N.abstraction (state-sorted (N.extend Γ (state r)) r)
    (N.abstraction (T.code-sorted (N.extend (N.extend Γ (state r)) (state r)) r)
      (step-body-typed r (N.lookup-var (fsuc fzero)) (N.lookup-var fzero))))

run : Nat → N.Term n → N.Term n
run r context = R.app (T.fold context (state r) (zero-state r) (step-state r)) (T.encode r D.leaf)
run-typed : {Γ : N.Context n} {context : N.Term n} (r : Nat)
  → N.Typ Γ context (T.code-type (input-rank r))
  → N.Typ Γ (run r context) (T.code-type r)
run-typed {Γ = Γ} r hc = L.arrow-apply
  (T.fold-typed (input-rank r) hc (state-sorted Γ r)
    (zero-state-typed Γ r) (step-state-typed Γ r)) (T.encode-typed Γ r D.leaf)

program : Nat → N.Term n
program r = R.lam (T.code-type (input-rank r)) (run r (R.var fzero))
program-typed : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (program r) (L.arrow (T.code-type (input-rank r)) (T.code-type r))
program-typed Γ r = N.abstraction (T.code-sorted Γ (input-rank r))
  (run-typed r (N.lookup-var fzero))

right-list : D.Tree → Nat → D.Tree
right-list D.leaf k = D.leaf
right-list (D.node l tail) k = D.node (D.tag 2 (D.field1 (D.number k))) (right-list tail (suc k))

successor-replace : (σ : Fin m → N.Term n) (r : Nat) (k : N.Term m)
  → R.replace σ (successor r k) ≡ successor r (R.replace σ k)
successor-replace σ r k = Natural.node-replace σ r (T.encode r D.leaf) k
  ∙ cong (λ z → C.node r z (R.replace σ k)) (Natural.encode-replace σ r D.leaf)
variable-code-replace : (σ : Fin m → N.Term n) (r : Nat) (k : N.Term m)
  → R.replace σ (variable-code r k) ≡ variable-code r (R.replace σ k)
variable-code-replace σ r k = Natural.node-replace σ r (T.encode r (D.number 2)) (C.node r k (T.encode r D.leaf))
  ∙ cong₂ (C.node r) (Natural.encode-replace σ r (D.number 2))
    (Natural.node-replace σ r k (T.encode r D.leaf)
      ∙ cong (C.node r (R.replace σ k)) (Natural.encode-replace σ r D.leaf))
step-body-replace : (σ : Fin m → N.Term n) (r : Nat) (tail k : N.Term m)
  → R.replace σ (step-body r tail k) ≡ step-body r (R.replace σ tail) (R.replace σ k)
step-body-replace σ r tail k = Natural.node-replace σ r (variable-code r k) (R.app tail (successor r k))
  ∙ cong₂ (C.node r) (variable-code-replace σ r k)
    (cong (R.app (R.replace σ tail)) (successor-replace σ r k))

step-telescope : (r : Nat) → Tel.Telescope n
  (input-rank r St.∷ input-rank r St.∷ T.code-rank r St.∷ St.[]) (T.code-rank r)
step-telescope r = Tel.bind (state r) (Tel.bind (state r) (Tel.bind (T.code-type r) (Tel.end (T.code-type r))))
step-arguments : (left tail k : N.Term n) → Fin 3 → N.Term n
step-arguments left tail k i = St.fin-cases (λ _ → N.Term _) i left
  (λ j → St.fin-cases (λ _ → N.Term _) j tail (λ _ → k))

step-beta : (r : Nat) (left tail k : N.Term n)
  → R.Steps (R.app (R.app (R.app (step-state r) left) tail) k) (step-body r tail k)
step-beta r left tail k = subst (λ endpoints → R.Steps (fst endpoints) (snd endpoints))
  (λ i → R.app (R.app (R.app (Algebra.replace-id (step-state r) i) left) tail) k ,
    step-body-replace (Fold.filled (step-telescope r) R.var (step-arguments left tail k)) r
      (R.var (fsuc fzero)) (R.var fzero) i)
  (Fold.fold-beta (step-telescope r) (step-body r (R.var (fsuc fzero)) (R.var fzero)) R.var
    (step-arguments left tail k))

steps-rename : (ρ : Fin m → Fin n) {t u : N.Term m}
  → R.Steps t u → R.Steps (R.rename ρ t) (R.rename ρ u)
steps-rename ρ R.done = R.done
steps-rename ρ (R.next p ps) = R.next (Algebra.step-rename ρ p) (steps-rename ρ ps)
node-steps : {l l′ t t′ : N.Term n} (r : Nat) → R.Steps l l′ → R.Steps t t′
  → R.Steps (C.node r l t) (C.node r l′ t′)
node-steps r pl pt = R.steps-lam R.done (R.steps-lam R.done
  (R.steps-lam R.done (R.steps-app (R.steps-app R.done
    (R.steps-app (R.steps-app (R.steps-app
      (steps-rename fsuc (steps-rename fsuc (steps-rename fsuc pl))) R.done) R.done) R.done))
    (R.steps-app (R.steps-app (R.steps-app
      (steps-rename fsuc (steps-rename fsuc (steps-rename fsuc pt))) R.done) R.done) R.done))))

variable-encoded : (r k : Nat)
  → R.Steps (variable-code r (T.encode {n = n} r (D.number k)))
      (T.encode r (D.tag 2 (D.field1 (D.number k))))
variable-encoded {n = n} r k = R.steps-trans
  (node-steps {n = n} {l = T.encode r (D.number 2)} {l′ = T.encode r (D.number 2)}
    {t = C.node r (T.encode r (D.number k)) (T.encode r D.leaf)}
    {t′ = T.encode r (D.field1 (D.number k))} r R.done
    (Natural.node-encoded-beta {n = n} r (D.number k) D.leaf))
  (Natural.node-encoded-beta {n = n} r (D.number 2) (D.field1 (D.number k)))

body-computes : (r : Nat) (t : D.Tree) (k : Nat)
  → R.Steps (R.app (T.body t (zero-state r) (step-state r)) (T.encode {n = n} r (D.number k)))
      (T.encode r (right-list t k))
body-computes r D.leaf k = subst (R.Steps _)
  (Natural.encode-replace (R.single (T.encode r (D.number k))) r D.leaf) (R.next R.beta R.done)
body-computes r (D.node l tail) k = R.steps-trans
  (step-beta r (T.body l (zero-state r) (step-state r))
    (T.body tail (zero-state r) (step-state r)) (T.encode r (D.number k)))
  (R.steps-trans
    (node-steps r (variable-encoded r k)
      (R.steps-trans (R.steps-app R.done (Natural.node-encoded-beta r D.leaf (D.number k)))
        (body-computes r tail (suc k))))
    (Natural.node-encoded-beta r (D.tag 2 (D.field1 (D.number k))) (right-list tail (suc k))))

run-computes : (r : Nat) (t : D.Tree)
  → R.Steps (run r (T.encode {n = n} (input-rank r) t)) (T.encode r (right-list t zero))
run-computes r t = R.steps-trans
  (R.steps-app (T.fold-beta (input-rank r) t (state r) (zero-state r) (step-state r)) R.done)
  (body-computes r t zero)

zero-state-replace : (σ : Fin m → N.Term n) (r : Nat)
  → R.replace σ (zero-state r) ≡ zero-state r
zero-state-replace σ r = cong (R.lam (T.code-type r))
  (Natural.encode-replace (R.liftSubstitution σ) r D.leaf)
step-state-replace : (σ : Fin m → N.Term n) (r : Nat)
  → R.replace σ (step-state r) ≡ step-state r
step-state-replace σ r = cong (R.lam (state r)) (cong (R.lam (state r))
  (cong (R.lam (T.code-type r))
    (step-body-replace (R.liftSubstitution (R.liftSubstitution (R.liftSubstitution σ))) r
      (R.var (fsuc fzero)) (R.var fzero))))
run-replace : (σ : Fin m → N.Term n) (r : Nat) (context : N.Term m)
  → R.replace σ (run r context) ≡ run r (R.replace σ context)
run-replace σ r context i = R.app
  (T.fold (R.replace σ context) (state r) (zero-state-replace σ r i) (step-state-replace σ r i))
  (Natural.encode-replace σ r D.leaf i)
program-beta : (r : Nat) (context : N.Term n)
  → R.Steps (R.app (program r) context) (run r context)
program-beta r context = subst (R.Steps _)
  (run-replace (R.single context) r (R.var fzero)) (R.next R.beta R.done)
program-computes : (r : Nat) (t : D.Tree)
  → R.Steps (R.app (program r) (T.encode {n = n} (input-rank r) t))
      (T.encode r (right-list t zero))
program-computes r t = R.steps-trans (program-beta r (T.encode (input-rank r) t)) (run-computes r t)

-- The output is exactly the existing scoped four-sort substitution data.
-- This establishes scope and field agreement, not its Sub proof certificate.
import CombinatoryIntrinsicCertificates as Intrinsic
import CombinatoryIntrinsicRuleProofs as Index
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat using (_+_)

open import CombinatoryIntrinsicIdentity public using
  (identity-images-from; identity-images; identity-lookup-from; identity-lookup)

numbered-images : Nat → Nat → D.Tree
numbered-images zero k = D.leaf
numbered-images (suc n) k = D.node (D.tag 2 (D.field1 (D.number k))) (numbered-images n (suc k))
right-context : (Γ : Intrinsic.Context n) (k : Nat)
  → right-list (Index.context Γ) k ≡ numbered-images n k
right-context Intrinsic.empty k = refl
right-context (Intrinsic.extend Γ r A) k = cong (D.node (D.tag 2 (D.field1 (D.number k))))
  (right-context Γ (suc k))

images-index : (m : Nat) (ρ : Fin m → Fin n) (k : Nat)
  → ((i : Fin m) → St.index (ρ i) ≡ k + St.index i)
  → Index.images (identity-images-from m ρ) ≡ numbered-images m k
images-index zero ρ k p = refl
images-index (suc m) ρ k p = cong₂ D.node
  (cong (λ j → D.tag 2 (D.field1 (D.number j))) (p fzero ∙ Nat.+-zero k))
  (images-index m (λ i → ρ (fsuc i)) (suc k)
    (λ i → p (fsuc i) ∙ Nat.+-suc k (St.index i)))
identity-index : (n : Nat) → Index.images (identity-images n) ≡ numbered-images n zero
identity-index n = images-index n (λ i → i) zero (λ i → refl)

context-computes : (r : Nat) (Γ : Intrinsic.Context m)
  → R.Steps (R.app (program r) (T.encode {n = n} (input-rank r) (Index.context Γ)))
      (T.encode r (Index.images (identity-images m)))
context-computes {m = m} {n = n} r Γ = subst (λ output → R.Steps
  (R.app (program r) (T.encode {n = n} (input-rank r) (Index.context Γ))) (T.encode r output))
  (right-context Γ zero ∙ sym (identity-index m)) (program-computes r (Index.context Γ))
