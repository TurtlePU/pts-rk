{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchTreeView where

-- A native head view with four homogeneous Tree_r fields: the lowered
-- whole tree, a leaf/node tag, and the two lowered children.  All projections
-- work for arbitrary native state inhabitants.  Constructor computation is
-- proved separately; no no-junk principle is assumed for Church functions.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryDataTree as D
import NativeTyping as N
import NativeChurchTree as Tree
import NativeChurchTreeConstructors as Node
import NativeChurchTreeNaturality as Natural
import NativeChurchPair as Pair
import NativeLeibniz as L
import NativeAlgebra as Algebra
import NativeSubstitution as Sub
import NativeCatalogueTelescope as Tel
import NativeTelescopeFold as Fold
import CatalogueStages as St
import BoundedReduction as R
private variable n m : Nat

half : Nat → N.Term n
half r = Pair.pair-type (Tree.code-rank r) (Tree.code-type r) (Tree.code-type r)
half-rank : Nat → Nat
half-rank r = Pair.pair-rank (Tree.code-rank r) (Tree.code-rank r) (Tree.code-rank r)
half-sorted : (Γ : N.Context n) (r : Nat) → N.Typ Γ (half r) (R.U (half-rank r))
half-sorted Γ r = Pair.pair-sorted (Tree.code-rank r) (Tree.code-sorted Γ r) (Tree.code-sorted Γ r)
state : Nat → N.Term n
state r = Pair.pair-type (half-rank r) (half r) (half r)
input-rank : Nat → Nat
input-rank r = Pair.pair-rank (half-rank r) (half-rank r) (half-rank r)
state-sorted : (Γ : N.Context n) (r : Nat) → N.Typ Γ (state r) (R.U (input-rank r))
state-sorted Γ r = Pair.pair-sorted (half-rank r) (half-sorted Γ r) (half-sorted Γ r)

half-pack : Nat → N.Term n → N.Term n → N.Term n
half-pack r x y = Pair.pair (Tree.code-rank r) (Tree.code-type r) (Tree.code-type r) x y
pack : Nat → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
pack r whole tag left right = Pair.pair (half-rank r) (half r) (half r)
  (half-pack r whole tag) (half-pack r left right)
half-pack-typed : {Γ : N.Context n} {x y : N.Term n} (r : Nat)
  → N.Typ Γ x (Tree.code-type r) → N.Typ Γ y (Tree.code-type r)
  → N.Typ Γ (half-pack r x y) (half r)
half-pack-typed {Γ = Γ} r hx hy = Pair.pair-typed (Tree.code-rank r)
  (Tree.code-sorted Γ r) (Tree.code-sorted Γ r) hx hy
pack-typed : {Γ : N.Context n} {whole tag left right : N.Term n} (r : Nat)
  → N.Typ Γ whole (Tree.code-type r) → N.Typ Γ tag (Tree.code-type r)
  → N.Typ Γ left (Tree.code-type r) → N.Typ Γ right (Tree.code-type r)
  → N.Typ Γ (pack r whole tag left right) (state r)
pack-typed {Γ = Γ} r hw ht hl hr = Pair.pair-typed (half-rank r)
  (half-sorted Γ r) (half-sorted Γ r) (half-pack-typed r hw ht) (half-pack-typed r hl hr)

first second : N.Term n → N.Term n → N.Term n
first A p = Pair.eliminate p A (Pair.select-left A A)
second A p = Pair.eliminate p A (Pair.select-right A A)
first-typed : {Γ : N.Context n} {A p : N.Term n} (a : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ p (Pair.pair-type a A A) → N.Typ Γ (first A p) A
first-typed a hA hp = Pair.eliminate-typed a hp hA (Pair.select-left-typed hA hA)
second-typed : {Γ : N.Context n} {A p : N.Term n} (a : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ p (Pair.pair-type a A A) → N.Typ Γ (second A p) A
second-typed a hA hp = Pair.eliminate-typed a hp hA (Pair.select-right-typed hA hA)
whole tag left right : Nat → N.Term n → N.Term n
whole r p = first (Tree.code-type r) (first (half r) p)
tag r p = second (Tree.code-type r) (first (half r) p)
left r p = first (Tree.code-type r) (second (half r) p)
right r p = second (Tree.code-type r) (second (half r) p)
whole-typed : {Γ : N.Context n} {p : N.Term n} (r : Nat)
  → N.Typ Γ p (state r) → N.Typ Γ (whole r p) (Tree.code-type r)
whole-typed {Γ = Γ} r hp = first-typed (Tree.code-rank r) (Tree.code-sorted Γ r)
  (first-typed (half-rank r) (half-sorted Γ r) hp)
tag-typed : {Γ : N.Context n} {p : N.Term n} (r : Nat)
  → N.Typ Γ p (state r) → N.Typ Γ (tag r p) (Tree.code-type r)
tag-typed {Γ = Γ} r hp = second-typed (Tree.code-rank r) (Tree.code-sorted Γ r)
  (first-typed (half-rank r) (half-sorted Γ r) hp)
left-typed : {Γ : N.Context n} {p : N.Term n} (r : Nat)
  → N.Typ Γ p (state r) → N.Typ Γ (left r p) (Tree.code-type r)
left-typed {Γ = Γ} r hp = first-typed (Tree.code-rank r) (Tree.code-sorted Γ r)
  (second-typed (half-rank r) (half-sorted Γ r) hp)
right-typed : {Γ : N.Context n} {p : N.Term n} (r : Nat)
  → N.Typ Γ p (state r) → N.Typ Γ (right r p) (Tree.code-type r)
right-typed {Γ = Γ} r hp = second-typed (Tree.code-rank r) (Tree.code-sorted Γ r)
  (second-typed (half-rank r) (half-sorted Γ r) hp)

leaf-state : Nat → N.Term n
leaf-state r = pack r (Tree.encode r D.leaf) (Tree.encode r (D.number zero))
  (Tree.encode r D.leaf) (Tree.encode r D.leaf)
leaf-state-typed : (Γ : N.Context n) (r : Nat) → N.Typ Γ (leaf-state r) (state r)
leaf-state-typed Γ r = pack-typed r (Tree.encode-typed Γ r D.leaf) (Tree.encode-typed Γ r (D.number zero))
  (Tree.encode-typed Γ r D.leaf) (Tree.encode-typed Γ r D.leaf)
node-body : Nat → N.Term n → N.Term n → N.Term n
node-body r l t = pack r (Node.node r (whole r l) (whole r t)) (Tree.encode r (D.number 1))
  (whole r l) (whole r t)
node-body-typed : {Γ : N.Context n} {l t : N.Term n} (r : Nat)
  → N.Typ Γ l (state r) → N.Typ Γ t (state r) → N.Typ Γ (node-body r l t) (state r)
node-body-typed {Γ = Γ} r hl ht = pack-typed r
  (Node.node-typed r (whole-typed r hl) (whole-typed r ht))
  (Tree.encode-typed Γ r (D.number 1)) (whole-typed r hl) (whole-typed r ht)
node-state : Nat → N.Term n
node-state r = R.lam (state r) (R.lam (state r) (node-body r (R.var (fsuc fzero)) (R.var fzero)))
node-state-typed : (Γ : N.Context n) (r : Nat) → N.Typ Γ (node-state r) (Tree.branch (state r))
node-state-typed Γ r = N.abstraction (state-sorted Γ r)
  (N.abstraction (state-sorted (N.extend Γ (state r)) r)
    (node-body-typed r (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))
view : Nat → N.Term n → N.Term n
view r t = Tree.fold t (state r) (leaf-state r) (node-state r)
view-typed : {Γ : N.Context n} {t : N.Term n} (r : Nat)
  → N.Typ Γ t (Tree.code-type (input-rank r)) → N.Typ Γ (view r t) (state r)
view-typed {Γ = Γ} r ht = Tree.fold-typed (input-rank r) ht (state-sorted Γ r)
  (leaf-state-typed Γ r) (node-state-typed Γ r)
program : Nat → N.Term n
program r = R.lam (Tree.code-type (input-rank r)) (view r (R.var fzero))
program-typed : (Γ : N.Context n) (r : Nat)
  → N.Typ Γ (program r) (L.arrow (Tree.code-type (input-rank r)) (state r))
program-typed Γ r = N.abstraction (Tree.code-sorted Γ (input-rank r))
  (view-typed r (N.lookup-var fzero))

first-steps : (A : N.Term n) {p q : N.Term n} → R.Steps p q → R.Steps (first A p) (first A q)
first-steps A p = R.steps-app (R.steps-app p R.done) R.done
second-steps : (A : N.Term n) {p q : N.Term n} → R.Steps p q → R.Steps (second A p) (second A q)
second-steps A p = R.steps-app (R.steps-app p R.done) R.done
first-beta : (a : Nat) (A x y : N.Term n)
  → R.Steps (first A (Pair.pair a A A x y)) x
first-beta a A x y = R.steps-trans
  (Pair.eliminate-beta a A A x y A (Pair.select-left A A)) (Pair.select-left-beta A A x y)
second-beta : (a : Nat) (A x y : N.Term n)
  → R.Steps (second A (Pair.pair a A A x y)) y
second-beta a A x y = R.steps-trans
  (Pair.eliminate-beta a A A x y A (Pair.select-right A A)) (Pair.select-right-beta A A x y)

whole-pack : (r : Nat) (w a l t : N.Term n) → R.Steps (whole r (pack r w a l t)) w
whole-pack r w a l t = R.steps-trans
  (first-steps (Tree.code-type r) (first-beta (half-rank r) (half r) (half-pack r w a) (half-pack r l t)))
  (first-beta (Tree.code-rank r) (Tree.code-type r) w a)
tag-pack : (r : Nat) (w a l t : N.Term n) → R.Steps (tag r (pack r w a l t)) a
tag-pack r w a l t = R.steps-trans
  (second-steps (Tree.code-type r) (first-beta (half-rank r) (half r) (half-pack r w a) (half-pack r l t)))
  (second-beta (Tree.code-rank r) (Tree.code-type r) w a)
left-pack : (r : Nat) (w a l t : N.Term n) → R.Steps (left r (pack r w a l t)) l
left-pack r w a l t = R.steps-trans
  (first-steps (Tree.code-type r) (second-beta (half-rank r) (half r) (half-pack r w a) (half-pack r l t)))
  (first-beta (Tree.code-rank r) (Tree.code-type r) l t)
right-pack : (r : Nat) (w a l t : N.Term n) → R.Steps (right r (pack r w a l t)) t
right-pack r w a l t = R.steps-trans
  (second-steps (Tree.code-type r) (second-beta (half-rank r) (half r) (half-pack r w a) (half-pack r l t)))
  (second-beta (Tree.code-rank r) (Tree.code-type r) l t)

private
  shift2-replace : (σ : Fin m → N.Term n) (t : N.Term m)
    → R.replace (R.liftSubstitution (R.liftSubstitution σ)) (R.shift (R.shift t))
      ≡ R.shift (R.shift (R.replace σ t))
  shift2-replace σ t = Algebra.replace-shift (R.liftSubstitution σ) (R.shift t)
    ∙ cong R.shift (Algebra.replace-shift σ t)
  pair-replace : (σ : Fin m → N.Term n) (a : Nat) (A B x y : N.Term m)
    → R.replace σ (Pair.pair a A B x y)
      ≡ Pair.pair a (R.replace σ A) (R.replace σ B) (R.replace σ x) (R.replace σ y)
  pair-replace σ a A B x y = cong (R.lam (R.U a))
    (cong₂ R.lam
      (Pair.continuation-replace (R.liftSubstitution σ) (R.shift A) (R.shift B) (R.var fzero)
        ∙ cong₂ (λ D E → Pair.continuation D E (R.var fzero))
          (Algebra.replace-shift σ A) (Algebra.replace-shift σ B))
      (cong₂ (λ u v → R.app (R.app (R.var fzero) u) v) (shift2-replace σ x) (shift2-replace σ y)))

half-pack-replace : (σ : Fin m → N.Term n) (r : Nat) (x y : N.Term m)
  → R.replace σ (half-pack r x y) ≡ half-pack r (R.replace σ x) (R.replace σ y)
half-pack-replace σ r x y = pair-replace σ (Tree.code-rank r) (Tree.code-type r) (Tree.code-type r) x y
pack-replace : (σ : Fin m → N.Term n) (r : Nat) (w a l t : N.Term m)
  → R.replace σ (pack r w a l t)
    ≡ pack r (R.replace σ w) (R.replace σ a) (R.replace σ l) (R.replace σ t)
pack-replace σ r w a l t = pair-replace σ (half-rank r) (half r) (half r) (half-pack r w a) (half-pack r l t)
  ∙ cong₂ (Pair.pair (half-rank r) (half r) (half r)) (half-pack-replace σ r w a) (half-pack-replace σ r l t)

whole-replace : (σ : Fin m → N.Term n) (r : Nat) (t : N.Term m)
  → R.replace σ (whole r t) ≡ whole r (R.replace σ t)
whole-replace σ r t = refl
node-body-replace : (σ : Fin m → N.Term n) (r : Nat) (l t : N.Term m)
  → R.replace σ (node-body r l t) ≡ node-body r (R.replace σ l) (R.replace σ t)
node-body-replace σ r l t = pack-replace σ r (Node.node r (whole r l) (whole r t))
  (Tree.encode r (D.number 1)) (whole r l) (whole r t)
  ∙ (λ i → pack r (Natural.node-replace σ r (whole r l) (whole r t) i)
      (Natural.encode-replace σ r (D.number 1) i) (whole r (R.replace σ l)) (whole r (R.replace σ t)))
leaf-state-replace : (σ : Fin m → N.Term n) (r : Nat) → R.replace σ (leaf-state r) ≡ leaf-state r
leaf-state-replace σ r = pack-replace σ r (Tree.encode r D.leaf) (Tree.encode r (D.number zero))
  (Tree.encode r D.leaf) (Tree.encode r D.leaf)
  ∙ (λ i → pack r (Natural.encode-replace σ r D.leaf i) (Natural.encode-replace σ r (D.number zero) i)
      (Natural.encode-replace σ r D.leaf i) (Natural.encode-replace σ r D.leaf i))
node-state-replace : (σ : Fin m → N.Term n) (r : Nat) → R.replace σ (node-state r) ≡ node-state r
node-state-replace σ r = cong (R.lam (state r)) (cong (R.lam (state r))
  (node-body-replace (R.liftSubstitution (R.liftSubstitution σ)) r (R.var (fsuc fzero)) (R.var fzero)))
replace : (σ : Fin m → N.Term n) (r : Nat) (t : N.Term m)
  → R.replace σ (view r t) ≡ view r (R.replace σ t)
replace σ r t i = Tree.fold (R.replace σ t) (state r) (leaf-state-replace σ r i) (node-state-replace σ r i)

node-telescope : (r : Nat) → Tel.Telescope n
  (input-rank r St.∷ input-rank r St.∷ St.[]) (input-rank r)
node-telescope r = Tel.bind (state r) (Tel.bind (state r) (Tel.end (state r)))
node-arguments : (l t : N.Term n) → Fin 2 → N.Term n
node-arguments l t i = R.caseFin i l (λ _ → t)
node-state-beta : (r : Nat) (l t : N.Term n)
  → R.Steps (R.app (R.app (node-state r) l) t) (node-body r l t)
node-state-beta r l t = subst (λ endpoints → R.Steps (fst endpoints) (snd endpoints))
  (λ i → R.app (R.app (Algebra.replace-id (node-state r) i) l) t ,
    node-body-replace (Fold.filled (node-telescope r) R.var (node-arguments l t)) r
      (R.var (fsuc fzero)) (R.var fzero) i)
  (Fold.fold-beta (node-telescope r) (node-body r (R.var (fsuc fzero)) (R.var fzero)) R.var (node-arguments l t))
leaf-beta : (r : Nat) → R.Steps (view r (Tree.encode {n = n} (input-rank r) D.leaf)) (leaf-state r)
leaf-beta r = Tree.fold-beta (input-rank r) D.leaf (state r) (leaf-state r) (node-state r)
node-beta : (r : Nat) (l t : N.Term n)
  → R.Steps (view r (Node.node (input-rank r) l t)) (node-body r (view r l) (view r t))
node-beta r l t = R.steps-trans
  (Node.fold-node-beta (input-rank r) l t (state r) (leaf-state r) (node-state r))
  (node-state-beta r (view r l) (view r t))
program-beta : (r : Nat) (t : N.Term n) → R.Steps (R.app (program r) t) (view r t)
program-beta r t = subst (R.Steps _) (replace (R.single t) r (R.var fzero)) (R.next R.beta R.done)

whole-steps : (r : Nat) {p q : N.Term n} → R.Steps p q → R.Steps (whole r p) (whole r q)
whole-steps r p = first-steps (Tree.code-type r) (first-steps (half r) p)
tag-steps : (r : Nat) {p q : N.Term n} → R.Steps p q → R.Steps (tag r p) (tag r q)
tag-steps r p = second-steps (Tree.code-type r) (first-steps (half r) p)
left-steps : (r : Nat) {p q : N.Term n} → R.Steps p q → R.Steps (left r p) (left r q)
left-steps r p = first-steps (Tree.code-type r) (second-steps (half r) p)
right-steps : (r : Nat) {p q : N.Term n} → R.Steps p q → R.Steps (right r p) (right r q)
right-steps r p = second-steps (Tree.code-type r) (second-steps (half r) p)

lower : Nat → N.Term n → N.Term n
lower r t = whole r (view r t)
lower-typed : {Γ : N.Context n} {t : N.Term n} (r : Nat)
  → N.Typ Γ t (Tree.code-type (input-rank r)) → N.Typ Γ (lower r t) (Tree.code-type r)
lower-typed r h = whole-typed r (view-typed r h)

lower-leaf : (r : Nat)
  → R.Steps (lower r (Tree.encode {n = n} (input-rank r) D.leaf)) (Tree.encode r D.leaf)
lower-leaf r = R.steps-trans (whole-steps r (leaf-beta r))
  (whole-pack r (Tree.encode r D.leaf) (Tree.encode r D.leaf) (Tree.encode r D.leaf) (Tree.encode r D.leaf))
lower-node : (r : Nat) (l t : N.Term n)
  → R.Steps (lower r (Node.node (input-rank r) l t)) (Node.node r (lower r l) (lower r t))
lower-node r l t = R.steps-trans (whole-steps r (node-beta r l t))
  (whole-pack r (Node.node r (lower r l) (lower r t)) (Tree.encode r (D.number 1)) (lower r l) (lower r t))
left-node : (r : Nat) (l t : N.Term n)
  → R.Steps (left r (view r (Node.node (input-rank r) l t))) (lower r l)
left-node r l t = R.steps-trans (left-steps r (node-beta r l t))
  (left-pack r (Node.node r (lower r l) (lower r t)) (Tree.encode r (D.number 1)) (lower r l) (lower r t))
right-node : (r : Nat) (l t : N.Term n)
  → R.Steps (right r (view r (Node.node (input-rank r) l t))) (lower r t)
right-node r l t = R.steps-trans (right-steps r (node-beta r l t))
  (right-pack r (Node.node r (lower r l) (lower r t)) (Tree.encode r (D.number 1)) (lower r l) (lower r t))
tag-node : (r : Nat) (l t : N.Term n)
  → R.Steps (tag r (view r (Node.node (input-rank r) l t))) (Tree.encode r (D.number 1))
tag-node r l t = R.steps-trans (tag-steps r (node-beta r l t))
  (tag-pack r (Node.node r (lower r l) (lower r t)) (Tree.encode r (D.number 1)) (lower r l) (lower r t))
tag-leaf : (r : Nat)
  → R.Steps (tag r (view r (Tree.encode {n = n} (input-rank r) D.leaf))) (Tree.encode r D.leaf)
tag-leaf r = R.steps-trans (tag-steps r (leaf-beta r))
  (tag-pack r (Tree.encode r D.leaf) (Tree.encode r D.leaf) (Tree.encode r D.leaf) (Tree.encode r D.leaf))

import NativeConfluence as Confluence

view-congruence : (r : Nat) {t u : N.Term n} → N.Beta t u → N.Beta (view r t) (view r u)
view-congruence r p = Algebra.beta-app (Algebra.beta-app (Algebra.beta-app p N.beta-refl) N.beta-refl) N.beta-refl
first-congruence : (A : N.Term n) {p q : N.Term n} → N.Beta p q → N.Beta (first A p) (first A q)
first-congruence A p = Algebra.beta-app (Algebra.beta-app p N.beta-refl) N.beta-refl
second-congruence : (A : N.Term n) {p q : N.Term n} → N.Beta p q → N.Beta (second A p) (second A q)
second-congruence A p = Algebra.beta-app (Algebra.beta-app p N.beta-refl) N.beta-refl
lower-congruence : (r : Nat) {t u : N.Term n} → N.Beta t u → N.Beta (lower r t) (lower r u)
lower-congruence r p = first-congruence (Tree.code-type r) (first-congruence (half r) (view-congruence r p))
lower-encoded : (r : Nat) (t : D.Tree)
  → N.Beta (lower r (Tree.encode {n = n} (input-rank r) t)) (Tree.encode r t)
lower-encoded r D.leaf = Confluence.steps-beta (lower-leaf r)
lower-encoded r (D.node l t) = N.beta-trans
  (lower-congruence r (N.beta-sym (Confluence.steps-beta (Natural.node-encoded-beta (input-rank r) l t))))
  (N.beta-trans (Confluence.steps-beta (lower-node r (Tree.encode (input-rank r) l) (Tree.encode (input-rank r) t)))
    (N.beta-trans (Natural.node-beta r (lower-encoded r l) (lower-encoded r t))
      (Confluence.steps-beta (Natural.node-encoded-beta r l t))))
left-encoded : (r : Nat) (l t : D.Tree)
  → N.Beta (left r (view r (Tree.encode {n = n} (input-rank r) (D.node l t)))) (Tree.encode r l)
left-encoded r l t = N.beta-trans
  (first-congruence (Tree.code-type r) (second-congruence (half r)
    (view-congruence r (N.beta-sym (Confluence.steps-beta (Natural.node-encoded-beta (input-rank r) l t))))))
  (N.beta-trans (Confluence.steps-beta (left-node r (Tree.encode (input-rank r) l) (Tree.encode (input-rank r) t)))
    (lower-encoded r l))
right-encoded : (r : Nat) (l t : D.Tree)
  → N.Beta (right r (view r (Tree.encode {n = n} (input-rank r) (D.node l t)))) (Tree.encode r t)
right-encoded r l t = N.beta-trans
  (second-congruence (Tree.code-type r) (second-congruence (half r)
    (view-congruence r (N.beta-sym (Confluence.steps-beta (Natural.node-encoded-beta (input-rank r) l t))))))
  (N.beta-trans (Confluence.steps-beta (right-node r (Tree.encode (input-rank r) l) (Tree.encode (input-rank r) t)))
    (lower-encoded r t))
