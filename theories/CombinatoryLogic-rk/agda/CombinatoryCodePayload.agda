{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCodePayload where

-- Prefix serialization cost: one symbol per constructor, i+1 symbols per
-- unary natural/finite index. All four children and all atom parameters
-- contribute; no rank, index, exposure position or annotation is free.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CatalogueBasis as B
import CatalogueStages as S
import CatalogueRankBounds as R
import CombinatoryAnnotatedCode as A
import CombinatoryCodeLevels as L
import CombinatoryFullMeasure as Full
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

basis-size : B.Atom → Nat
basis-size (B.K a b) = suc (suc a + suc b)
basis-size (B.P a b) = suc (suc a + suc b)
basis-size (B.S a b c) = suc (suc a + (suc b + suc c))
basis-size (B.I1 a) = suc (suc a)
basis-size (B.I6 a b) = suc (suc a + suc b)
basis-size (B.I7 a b) = suc (suc a + suc b)
basis-size (B.P3 a b c) = suc (suc a + (suc b + suc c))

scheme-size : S.Scheme → Nat
scheme-size (S.full h e) = suc (basis-size h + suc (S.index e))
scheme-size (S.sort-tail h k e d) = suc (basis-size h + (suc (S.index k) + (suc (S.index e) + suc d)))
scheme-size (S.domain-prefix h j e) = suc (basis-size h + (suc (S.index j) + suc (S.index e)))

atom-size : A.CatalogueAtom → Nat
atom-size (A.base (A.K a b)) = suc (basis-size (B.K a b))
atom-size (A.base (A.P a b)) = suc (basis-size (B.P a b))
atom-size (A.base (A.S a b c)) = suc (basis-size (B.S a b c))
atom-size (A.classifier h) = suc (basis-size h)
atom-size (A.stage h) = suc (scheme-size h)
atom-size (A.I1 a) = basis-size (B.I1 a)
atom-size (A.I6 a b) = basis-size (B.I6 a b)
atom-size (A.I7 a b) = basis-size (B.I7 a b)
atom-size (A.P3 a b c) = basis-size (B.P3 a b c)

size : T.Code n → Nat
size (T.universe i) = suc (suc i)
size (T.atom h) = suc (atom-size h)
size (T.var i) = suc (suc (S.index i))
size (T.application a b D E f x) = suc (suc a + (suc b + (size D + (size E + (size f + size x)))))

private
  one-parameter : (r : Nat) → suc (suc r) ≤ 4 + 3 · r
  one-parameter r = 2 + 2 · r , solveℕ!
  two-parameters : (r : Nat) → suc (suc r + suc r) ≤ 4 + 3 · r
  two-parameters r = 1 + r , solveℕ!
  three-parameters : (r : Nat) → suc (suc r + (suc r + suc r)) ≡ 4 + 3 · r
  three-parameters r = solveℕ!

basis-bound : (h : B.Atom) → R.Parameters h r → basis-size h ≤ 4 + 3 · r
basis-bound {r = r} (B.K a b) (pa , pb) = ≤-trans
  (suc-≤-suc (≤-+-≤ (suc-≤-suc pa) (suc-≤-suc pb))) (two-parameters r)
basis-bound {r = r} (B.P a b) (pa , pb) = ≤-trans
  (suc-≤-suc (≤-+-≤ (suc-≤-suc pa) (suc-≤-suc pb))) (two-parameters r)
basis-bound {r = r} (B.S a b c) (pa , pb , pc) = subst (basis-size (B.S a b c) ≤_) (three-parameters r)
  (suc-≤-suc (≤-+-≤ (suc-≤-suc pa) (≤-+-≤ (suc-≤-suc pb) (suc-≤-suc pc))))
basis-bound {r = r} (B.I1 a) pa = ≤-trans (suc-≤-suc (suc-≤-suc pa)) (one-parameter r)
basis-bound {r = r} (B.I6 a b) (pa , pb) = ≤-trans
  (suc-≤-suc (≤-+-≤ (suc-≤-suc pa) (suc-≤-suc pb))) (two-parameters r)
basis-bound {r = r} (B.I7 a b) (pa , pb) = ≤-trans
  (suc-≤-suc (≤-+-≤ (suc-≤-suc pa) (suc-≤-suc pb))) (two-parameters r)
basis-bound {r = r} (B.P3 a b c) (pa , pb , pc) = subst (basis-size (B.P3 a b c) ≤_) (three-parameters r)
  (suc-≤-suc (≤-+-≤ (suc-≤-suc pa) (≤-+-≤ (suc-≤-suc pb) (suc-≤-suc pc))))

private
  full-padding : (r : Nat) → suc ((4 + 3 · r) + 7) ≤ 24 + 4 · r
  full-padding r = 12 + r , solveℕ!
  tail-padding : (r : Nat) → suc ((4 + 3 · r) + (7 + (7 + suc r))) ≤ 24 + 4 · r
  tail-padding r = 4 , solveℕ!
  domain-padding : (r : Nat) → suc ((4 + 3 · r) + (6 + 6)) ≤ 24 + 4 · r
  domain-padding r = 7 + r , solveℕ!

scheme-bound : (h : S.Scheme) → L.SchemeBound r h → scheme-size h ≤ 24 + 4 · r
scheme-bound {r = r} (S.full h e) p = ≤-trans
  (suc-≤-suc (≤-+-≤ (basis-bound h p) (≤-trans (R.index-bound e) (suc-≤-suc (R.arity-bound h)))))
  (full-padding r)
scheme-bound {r = r} (S.sort-tail h k e d) (p , pd) = ≤-trans
  (suc-≤-suc (≤-+-≤ (basis-bound h p)
    (≤-+-≤ k7 (≤-+-≤ (≤-trans (R.index-bound e) k7) (suc-≤-suc pd)))))
  (tail-padding r)
  where
  k7 = ≤-trans (R.index-bound k) (suc-≤-suc (R.arity-bound h))
scheme-bound {r = r} (S.domain-prefix h j e) p = ≤-trans
  (suc-≤-suc (≤-+-≤ (basis-bound h p)
    (≤-+-≤ j6 (≤-trans (R.index-bound e) j6)))) (domain-padding r)
  where
  j6 = ≤-trans (R.index-bound j) (R.arity-bound h)

private
  atom-padding : (r : Nat) → suc (4 + 3 · r) ≤ 25 + 4 · r
  atom-padding r = 20 + r , solveℕ!
  plain-padding : (r : Nat) → 4 + 3 · r ≤ 25 + 4 · r
  plain-padding r = 21 + r , solveℕ!

atom-bound : (h : A.CatalogueAtom) → L.AtomBound r h → atom-size h ≤ 25 + 4 · r
atom-bound {r = r} (A.base (A.K a b)) p = ≤-trans (suc-≤-suc (basis-bound (B.K a b) p)) (atom-padding r)
atom-bound {r = r} (A.base (A.P a b)) p = ≤-trans (suc-≤-suc (basis-bound (B.P a b) p)) (atom-padding r)
atom-bound {r = r} (A.base (A.S a b c)) p = ≤-trans (suc-≤-suc (basis-bound (B.S a b c) p)) (atom-padding r)
atom-bound {r = r} (A.classifier h) p = ≤-trans (suc-≤-suc (basis-bound h p)) (atom-padding r)
atom-bound (A.stage h) p = suc-≤-suc (scheme-bound h p)
atom-bound {r = r} (A.I1 a) p = ≤-trans (basis-bound (B.I1 a) p) (plain-padding r)
atom-bound {r = r} (A.I6 a b) p = ≤-trans (basis-bound (B.I6 a b) p) (plain-padding r)
atom-bound {r = r} (A.I7 a b) p = ≤-trans (basis-bound (B.I7 a b) p) (plain-padding r)
atom-bound {r = r} (A.P3 a b c) p = ≤-trans (basis-bound (B.P3 a b c) p) (plain-padding r)

-- The per-node bound also accounts for the ambient de Bruijn index range.
node-bound : Nat → Nat → Nat
node-bound r n = 32 + (4 · r + n)

private
  sort-padding : (r n : Nat) → suc (suc r) ≤ node-bound r n
  sort-padding r n = 30 + (3 · r + n) , solveℕ!
  label-padding : (r n : Nat) → suc (25 + 4 · r) ≤ node-bound r n
  label-padding r n = 6 + n , solveℕ!
  index-padding : (r n : Nat) → suc n ≤ node-bound r n
  index-padding r n = 31 + 4 · r , solveℕ!
  app-padding : (r n : Nat) → suc (suc r + suc r) ≤ node-bound r n
  app-padding r n = 29 + (2 · r + n) , solveℕ!
  one-node : (v : Nat) → v · 1 ≡ v
  one-node v = solveℕ!
  collect : (v d e f x : Nat) → v + (v · d + (v · e + (v · f + v · x))) ≡ v · suc (d + (e + (f + x)))
  collect v d e f x = solveℕ!
  expose : (a b d e f x : Nat) → suc (suc a + (suc b + (d + (e + (f + x)))))
    ≡ suc (suc a + suc b) + (d + (e + (f + x)))
  expose a b d e f x = solveℕ!

size-bound : (t : T.Code n) → L.Levels r t → size t ≤ node-bound r n · Full.size t
size-bound {n = n} {r = r} (T.universe i) p = subst (size {n = n} (T.universe i) ≤_) (sym (one-node (node-bound r n)))
  (≤-trans (suc-≤-suc (suc-≤-suc p)) (sort-padding r n))
size-bound {n = n} {r = r} (T.atom h) p = subst (size {n = n} (T.atom h) ≤_) (sym (one-node (node-bound r n)))
  (≤-trans (suc-≤-suc (atom-bound h p)) (label-padding r n))
size-bound {n = n} {r = r} (T.var i) p = subst (size (T.var i) ≤_) (sym (one-node (node-bound r n)))
  (≤-trans (suc-≤-suc (R.index-bound i)) (index-padding r n))
size-bound {n = n} {r = r} (T.application a b D E f x) (pa , pb , pD , pE , pf , px) =
  subst (_≤ node-bound r n · Full.size (T.application a b D E f x))
    (sym (expose a b (size D) (size E) (size f) (size x)))
    (subst (suc (suc a + suc b) + (size D + (size E + (size f + size x))) ≤_)
      (collect (node-bound r n) (Full.size D) (Full.size E) (Full.size f) (Full.size x))
      (≤-+-≤ (≤-trans (suc-≤-suc (≤-+-≤ (suc-≤-suc pa) (suc-≤-suc pb))) (app-padding r n))
        (≤-+-≤ (size-bound D pD) (≤-+-≤ (size-bound E pE) (≤-+-≤ (size-bound f pf) (size-bound x px))))))
