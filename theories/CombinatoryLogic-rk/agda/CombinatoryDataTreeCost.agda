{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDataTreeCost where

-- The concrete binary-tree quotation expands every unary number and fixed
-- tag. Construction counts traversal plus every allocated tree constructor.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CombinatoryDataTree as Data
import NativeChurchTreeBound as Tree
import CombinatoryCodePayload as Payload
import CatalogueBasis as B
import CatalogueStages as S
import CombinatoryAnnotatedCode as A
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

private
  grow : (a : Nat) → 64 · a ≤ 64 · suc a
  grow a = 64 , solveℕ!
  number-step : (n : Nat) → 4 + (4 · n + 1) ≡ 4 · suc n + 1
  number-step n = solveℕ!
  number-room : (n : Nat) → 4 · n + 1 ≤ 64 · suc n
  number-room n = 63 + 60 · n , solveℕ!
  tag-expose : (i : Nat) → 3 + (4 · i + 1) ≡ suc i · 4
  tag-expose i = solveℕ!
  tag-room : (i : Nat) → i ≤ 8 → 3 + (4 · i + 1) ≤ 36
  tag-room i p = subst (_≤ 36) (sym (tag-expose i)) (≤-·k {k = 4} (suc-≤-suc p))

number-weight : (n : Nat) → Tree.weight (Data.number n) ≡ 4 · n + 1
number-weight zero = refl
number-weight (suc n) = cong (4 +_) (number-weight n) ∙ number-step n

number-bound : (n : Nat) → Tree.weight (Data.number n) ≤ 64 · suc n
number-bound n = subst (_≤ 64 · suc n) (sym (number-weight n)) (number-room n)

private
  node : {l r a b : Nat} → l ≤ a → r ≤ b
    → 3 + l + r ≤ 3 + a + b
  node p q = ≤-+-≤ (≤-k+ {k = 3} p) q

  tag : (i : Nat) {t a : Nat} → i ≤ 8 → t ≤ a
    → 3 + Tree.weight (Data.number i) + t ≤ 36 + a
  tag i hi ht = ≤-+-≤ (≤-trans
    (subst (λ k → 3 + Tree.weight (Data.number i) ≤ 3 + k) (number-weight i) ≤-refl)
    (tag-room i hi)) ht

  distribute : (v a : Nat) → v + v · a ≡ v · suc a
  distribute v a = solveℕ!
  shape1 : (v a : Nat) → 36 + (3 + v · a + 1) ≡ 40 + v · (a)
  shape1 v a = solveℕ!
  pad1 : (a : Nat) → 36 + (3 + 64 · a + 1) ≤ 64 · suc (a)
  pad1 a = subst (_≤ 64 · suc (a)) (sym (shape1 64 a))
    (subst (40 + 64 · (a) ≤_) (distribute 64 (a))
      (≤-+k {m = 40} {n = 64} {k = 64 · (a)} (24 , refl)))
  shape2 : (v a b : Nat) → 36 + (3 + v · a + (3 + v · b + 1)) ≡ 43 + v · (a + (b))
  shape2 v a b = solveℕ!
  pad2 : (a b : Nat) → 36 + (3 + 64 · a + (3 + 64 · b + 1)) ≤ 64 · suc (a + (b))
  pad2 a b = subst (_≤ 64 · suc (a + (b))) (sym (shape2 64 a b))
    (subst (43 + 64 · (a + (b)) ≤_) (distribute 64 (a + (b)))
      (≤-+k {m = 43} {n = 64} {k = 64 · (a + (b))} (21 , refl)))
  shape3 : (v a b c : Nat) → 36 + (3 + v · a + (3 + v · b + (3 + v · c + 1))) ≡ 46 + v · (a + (b + (c)))
  shape3 v a b c = solveℕ!
  pad3 : (a b c : Nat) → 36 + (3 + 64 · a + (3 + 64 · b + (3 + 64 · c + 1))) ≤ 64 · suc (a + (b + (c)))
  pad3 a b c = subst (_≤ 64 · suc (a + (b + (c)))) (sym (shape3 64 a b c))
    (subst (46 + 64 · (a + (b + (c))) ≤_) (distribute 64 (a + (b + (c))))
      (≤-+k {m = 46} {n = 64} {k = 64 · (a + (b + (c)))} (18 , refl)))
  shape4 : (v a b c d : Nat) → 36 + (3 + v · a + (3 + v · b + (3 + v · c + (3 + v · d + 1)))) ≡ 49 + v · (a + (b + (c + (d))))
  shape4 v a b c d = solveℕ!
  pad4 : (a b c d : Nat) → 36 + (3 + 64 · a + (3 + 64 · b + (3 + 64 · c + (3 + 64 · d + 1)))) ≤ 64 · suc (a + (b + (c + (d))))
  pad4 a b c d = subst (_≤ 64 · suc (a + (b + (c + (d))))) (sym (shape4 64 a b c d))
    (subst (49 + 64 · (a + (b + (c + (d)))) ≤_) (distribute 64 (a + (b + (c + (d)))))
      (≤-+k {m = 49} {n = 64} {k = 64 · (a + (b + (c + (d))))} (15 , refl)))
  shape6 : (v a b c d e f : Nat) → 36 + (3 + v · a + (3 + v · b + (3 + v · c + (3 + v · d + (3 + v · e + (3 + v · f + 1)))))) ≡ 55 + v · (a + (b + (c + (d + (e + (f))))))
  shape6 v a b c d e f = solveℕ!
  pad6 : (a b c d e f : Nat) → 36 + (3 + 64 · a + (3 + 64 · b + (3 + 64 · c + (3 + 64 · d + (3 + 64 · e + (3 + 64 · f + 1)))))) ≤ 64 · suc (a + (b + (c + (d + (e + (f))))))
  pad6 a b c d e f = subst (_≤ 64 · suc (a + (b + (c + (d + (e + (f))))))) (sym (shape6 64 a b c d e f))
    (subst (55 + 64 · (a + (b + (c + (d + (e + (f)))))) ≤_) (distribute 64 (a + (b + (c + (d + (e + (f)))))))
      (≤-+k {m = 55} {n = 64} {k = 64 · (a + (b + (c + (d + (e + (f))))))} (9 , refl)))

  pack1 : (i : Nat) {x a : Nat} → i ≤ 8 → x ≤ 64 · a
    → 3 + Tree.weight (Data.number i) + (3 + x + 1) ≤ 64 · suc a
  pack1 i {a = a} hi hx = ≤-trans (tag i hi (node {r = 1} hx ≤-refl)) (pad1 a)
  pack2 : (i : Nat) {x y a b : Nat} → i ≤ 8
    → x ≤ 64 · a → y ≤ 64 · b
    → 3 + Tree.weight (Data.number i) + (3 + x + (3 + y + 1)) ≤ 64 · suc (a + b)
  pack2 i {a = a} {b} hi hx hy = ≤-trans (tag i hi (node hx (node {r = 1} hy ≤-refl))) (pad2 a b)
  pack3 : (i : Nat) {x y z a b c : Nat} → i ≤ 8
    → x ≤ 64 · a → y ≤ 64 · b → z ≤ 64 · c
    → 3 + Tree.weight (Data.number i) + (3 + x + (3 + y + (3 + z + 1))) ≤ 64 · suc (a + (b + c))
  pack3 i {a = a} {b} {c} hi hx hy hz = ≤-trans (tag i hi (node hx (node hy (node {r = 1} hz ≤-refl)))) (pad3 a b c)
  pack4 : (i : Nat) {w x y z a b c d : Nat} → i ≤ 8
    → w ≤ 64 · a → x ≤ 64 · b → y ≤ 64 · c → z ≤ 64 · d
    → 3 + Tree.weight (Data.number i) + (3 + w + (3 + x + (3 + y + (3 + z + 1)))) ≤ 64 · suc (a + (b + (c + d)))
  pack4 i {a = a} {b} {c} {d} hi hw hx hy hz = ≤-trans (tag i hi (node hw (node hx (node hy (node {r = 1} hz ≤-refl))))) (pad4 a b c d)

basis-bound : (h : B.Atom) → Tree.weight (Data.basis h) ≤ 64 · Payload.basis-size h
basis-bound (B.K a b) = pack2 0 {a = suc a} {b = suc b} (8 , refl) (number-bound a) (number-bound b)
basis-bound (B.P a b) = pack2 1 {a = suc a} {b = suc b} (7 , refl) (number-bound a) (number-bound b)
basis-bound (B.S a b c) = pack3 2 {a = suc a} {b = suc b} {c = suc c} (6 , refl) (number-bound a) (number-bound b) (number-bound c)
basis-bound (B.I1 a) = pack1 3 {a = suc a} (5 , refl) (number-bound a)
basis-bound (B.I6 a b) = pack2 4 {a = suc a} {b = suc b} (4 , refl) (number-bound a) (number-bound b)
basis-bound (B.I7 a b) = pack2 5 {a = suc a} {b = suc b} (3 , refl) (number-bound a) (number-bound b)
basis-bound (B.P3 a b c) = pack3 6 {a = suc a} {b = suc b} {c = suc c} (2 , refl) (number-bound a) (number-bound b) (number-bound c)

scheme-bound : (h : S.Scheme) → Tree.weight (Data.scheme h) ≤ 64 · Payload.scheme-size h
scheme-bound (S.full h e) = pack2 0 {a = Payload.basis-size h} {b = suc (S.index e)} (8 , refl) (basis-bound h) (number-bound (S.index e))
scheme-bound (S.sort-tail h k e d) = pack4 1 {a = Payload.basis-size h} {b = suc (S.index k)} {c = suc (S.index e)} {d = suc d} (7 , refl) (basis-bound h) (number-bound (S.index k)) (number-bound (S.index e)) (number-bound d)
scheme-bound (S.domain-prefix h j e) = pack3 2 {a = Payload.basis-size h} {b = suc (S.index j)} {c = suc (S.index e)} (6 , refl) (basis-bound h) (number-bound (S.index j)) (number-bound (S.index e))

atom-bound : (h : A.CatalogueAtom) → Tree.weight (Data.atom h) ≤ 64 · Payload.atom-size h
atom-bound (A.base (A.K a b)) = ≤-trans (basis-bound (B.K a b)) (grow (Payload.basis-size (B.K a b)))
atom-bound (A.base (A.P a b)) = ≤-trans (basis-bound (B.P a b)) (grow (Payload.basis-size (B.P a b)))
atom-bound (A.base (A.S a b c)) = ≤-trans (basis-bound (B.S a b c)) (grow (Payload.basis-size (B.S a b c)))
atom-bound (A.classifier h) = pack1 7 {a = Payload.basis-size h} (1 , refl) (basis-bound h)
atom-bound (A.stage h) = pack1 8 {a = Payload.scheme-size h} (0 , refl) (scheme-bound h)
atom-bound (A.I1 a) = basis-bound (B.I1 a)
atom-bound (A.I6 a b) = basis-bound (B.I6 a b)
atom-bound (A.I7 a b) = basis-bound (B.I7 a b)
atom-bound (A.P3 a b c) = basis-bound (B.P3 a b c)

annotated-bound : (t : T.Code n) → Tree.weight (Data.annotated t) ≤ 64 · Payload.size t
annotated-bound (T.universe r) = pack1 0 {a = suc r} (8 , refl) (number-bound r)
annotated-bound (T.atom h) = pack1 1 {a = Payload.atom-size h} (7 , refl) (atom-bound h)
annotated-bound (T.var i) = pack1 2 {a = suc (S.index i)} (6 , refl) (number-bound (S.index i))
annotated-bound (T.application a b D E f x) = ≤-trans
  (tag 3 (5 , refl) (node (number-bound a) (node (number-bound b)
    (node (annotated-bound D) (node (annotated-bound E) (node (annotated-bound f) (node {r = 1} (annotated-bound x) ≤-refl)))))))
  (pad6 (suc a) (suc b) (Payload.size D) (Payload.size E) (Payload.size f) (Payload.size x))

-- Input traversal is charged in unary payload units, and every output
-- allocation is charged separately. Tag expansion and all intermediate
-- fields belong to the returned tree, so no allocated nodes are discarded.
nodes : Data.Tree → Nat
nodes Data.leaf = 1
nodes (Data.node l r) = suc (nodes l + nodes r)

nodes-weight : (t : Data.Tree) → nodes t ≤ Tree.weight t
nodes-weight Data.leaf = ≤-refl
nodes-weight (Data.node l r) = ≤-trans (suc-≤-suc (≤-+-≤ (nodes-weight l) (nodes-weight r)))
  (2 , refl)

construction-work : T.Code n → Nat
construction-work t = Payload.size t + nodes (Data.annotated t)

private
  cost-collect : (a : Nat) → a + 64 · a ≡ 65 · a
  cost-collect a = solveℕ!

construction-bound : (t : T.Code n) → construction-work t ≤ 65 · Payload.size t
construction-bound t = subst (construction-work t ≤_) (cost-collect (Payload.size t))
  (≤-k+ {k = Payload.size t} (≤-trans (nodes-weight (Data.annotated t)) (annotated-bound t)))
