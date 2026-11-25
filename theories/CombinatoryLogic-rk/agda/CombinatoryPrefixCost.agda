{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixCost where

-- Eager tree-building cost for the ACTUAL prefix reannotator. Each call
-- charges one dispatch, traversal of the argument spine, and materialization
-- of its returned unary-payload tree, including intermediate trees. Rank/head
-- operations are unit primitives here; a machine simulation is separate.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
open import Cubical.Data.Nat using (_+_; _·_; _^_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Unit using (tt)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryPrefixReannotation as P
import CombinatoryCodePayload as Payload
import CombinatoryCodeLevels as L
import CombinatoryCodeHeight as H
import CombinatoryCodeSize as Size
import CombinatoryFullMeasure as Full
import FiniteBounds as B
private module T = A.Syntax A.CatalogueAtom
private variable n r s h : Nat

record Costed (X : Set) : Set where
  constructor measured
  field value : X
        work : Nat
open Costed public

maybe-size : Maybe (T.Code n) → Nat
maybe-size nothing = zero
maybe-size (just t) = Payload.size t

charge : Nat → Maybe (T.Code n) → Nat
charge l t = suc l + maybe-size t

join : (a b l : Nat) → Costed (Maybe (T.Code n)) → Costed (Maybe (T.Code n))
  → Costed (Maybe (T.Code n)) → T.Code n → Costed (Maybe (T.Code n))
join a b l D E f x = measured result (charge l result + (work D + (work E + work f)))
  where result = P.join a b (value D) (value E) (value f) x

annotate : P.Head → P.Arguments n → Costed (Maybe (T.Code n))
annotate {n = n} q P.empty = measured (just (T.atom (P.label q))) (charge {n = n} zero (just (T.atom (P.label q))))
annotate q (P.snoc xs x) with P.position (P.arity (P.classifier q)) (P.length xs)
... | nothing = measured nothing (suc (P.length xs))
... | just j = join (St.domain-rank (P.ranks (P.classifier q)) j)
  (St.suffix-rank (P.ranks (P.classifier q)) (P.tail-rank (P.classifier q)) (fsuc j)) (P.length xs)
  (annotate (P.domain (P.classifier q) j) xs) (annotate (P.family (P.classifier q) j) xs) (annotate q xs) x

annotate-agrees : (q : P.Head) (xs : P.Arguments n) → value (annotate q xs) ≡ P.annotate q xs
annotate-agrees q P.empty = refl
annotate-agrees q (P.snoc xs x) with P.position (P.arity (P.classifier q)) (P.length xs)
... | nothing = refl
... | just j = λ i → P.join
  (St.domain-rank (P.ranks (P.classifier q)) j)
  (St.suffix-rank (P.ranks (P.classifier q)) (P.tail-rank (P.classifier q)) (fsuc j))
  (annotate-agrees (P.domain (P.classifier q) j) xs i)
  (annotate-agrees (P.family (P.classifier q) j) xs i) (annotate-agrees q xs i) x

-- A bound for every intermediate prefix output; both numerical payloads and
-- the entire four-child annotation tree are included.
output-budget : Nat → Nat → Nat → Nat → Nat
output-budget n s h l = Payload.node-bound s n · 5 ^ suc (l + h)
local-budget : Nat → Nat → Nat → Nat → Nat
local-budget n s h l = suc l + output-budget n s h l
budget : Nat → Nat → Nat → Nat → Nat
budget n s h l = local-budget n s h l · 4 ^ suc l

private
  extract-size : (d : T.Code n) (t : Maybe (T.Code n)) → maybe-size t ≤ Payload.size (P.extract d t)
  extract-size d nothing = zero-≤
  extract-size d (just t) = ≤-refl

output-bound : (q : P.Head) (xs : P.Arguments n)
  → L.HeadBound r q → P.length xs · 2 + r ≤ s → L.ArgumentsBound s xs → H.ArgumentsBound xs h
  → maybe-size (P.annotate q xs) ≤ output-budget n s h (P.length xs)
output-bound {n = n} {r = r} {s = s} {h = h} q xs pq room ls hs = ≤-trans (extract-size (T.atom (P.label q)) (P.annotate q xs))
  (≤-trans (Payload.size-bound {n = n} {r = s} (P.annotated q xs)
      (L.prefix-levels {n = n} {r = r} {s = s} q xs pq room ls))
    (B.product-monotone {a = Payload.node-bound s n} {b = Payload.node-bound s n}
      {c = Full.size (P.annotated q xs)} {e = 5 ^ suc (P.length xs + h)} ≤-refl (≤-trans (Size.size-height (P.annotated q xs))
      (B.power-exponent-monotone 5 (4 , refl) (suc-≤-suc (H.prefix-height {n = n} {H = h} q xs hs))))))

private
  local-monotone : (n s h l : Nat) → local-budget n s h l ≤ local-budget n s h (suc l)
  local-monotone n s h l = ≤-+-≤ {m = suc l} {n = suc (suc l)} ≤-sucℕ
    (B.product-monotone {a = Payload.node-bound s n} {b = Payload.node-bound s n}
      {c = 5 ^ suc (l + h)} {e = 5 ^ suc (suc l + h)} ≤-refl
      (B.power-exponent-monotone 5 (4 , refl) (≤-sucℕ {n = suc (l + h)})))
  power-positive : (l : Nat) → 1 ≤ 4 ^ l
  power-positive zero = ≤-refl
  power-positive (suc l) = B.product-monotone {a = 1} {b = 4} {c = 1} {e = 4 ^ l} (3 , refl) (power-positive l)
  one : (v : Nat) → v · 1 ≡ v
  one v = solveℕ!
  local-within : (n s h l : Nat) → local-budget n s h l ≤ budget n s h l
  local-within n s h l = subst (_≤ budget n s h l) (one (local-budget n s h l))
    (B.product-monotone {a = local-budget n s h l} {b = local-budget n s h l} {c = 1} {e = 4 ^ suc l} ≤-refl (power-positive (suc l)))

  step : (n s h l : Nat) {c x y z : Nat}
    → c ≤ local-budget n s h (suc l)
    → x ≤ budget n s h l → y ≤ budget n s h l → z ≤ budget n s h l
    → c + (x + (y + z)) ≤ budget n s h (suc l)
  step n s h l {c} {x} {y} {z} pc px py pz = subst (λ v → c + (x + (y + z)) ≤ v) (collect v p)
    (≤-+-≤ (≤-trans pc local-power) (≤-+-≤ (≤-trans px raise)
      (≤-+-≤ (≤-trans py raise) (≤-trans pz raise))))
    where
    v = local-budget n s h (suc l)
    p = 4 ^ suc l
    raise : budget n s h l ≤ v · p
    raise = B.product-monotone (local-monotone n s h l) ≤-refl
    local-power : v ≤ v · p
    local-power = subst (_≤ v · p) (one v)
      (B.product-monotone {a = v} {b = v} {c = 1} {e = p} ≤-refl (power-positive (suc l)))
    collect : (v p : Nat) → v · p + (v · p + (v · p + v · p)) ≡ v · (4 · p)
    collect v p = solveℕ!

  room-step : (l r : Nat) → l · 2 + suc (suc r) ≡ suc l · 2 + r
  room-step l r = solveℕ!

work-bound : (q : P.Head) (xs : P.Arguments n)
  → L.HeadBound r q → P.length xs · 2 + r ≤ s → L.ArgumentsBound s xs → H.ArgumentsBound xs h
  → work (annotate q xs) ≤ budget n s h (P.length xs)
work-bound {n = n} {r = r} {s = s} {h = h} q P.empty pq room ls hs =
  ≤-trans (suc-≤-suc (output-bound {n = n} {r = r} {s = s} {h = h} q P.empty pq room ls hs)) (local-within n s h zero)
work-bound {n = n} {r = r} {s = s} {h = h} q (P.snoc xs x) pq room (ls , lx) (hs , hx)
  with P.position (P.arity (P.classifier q)) (P.length xs)
     | output-bound {n = n} {r = r} {s = s} {h = h} q (P.snoc xs x) pq room (ls , lx) (hs , hx)
... | nothing | out = ≤-trans (≤-trans ≤-sucℕ ≤SumLeft) (local-within n s h (suc (P.length xs)))
... | just j | out = step n s h (P.length xs)
  (≤-+-≤ {m = suc (P.length xs)} {n = suc (suc (P.length xs))} ≤-sucℕ
    (subst (_≤ output-budget n s h (suc (P.length xs)))
      (sym (cong maybe-size (λ i → P.join
        (St.domain-rank (P.ranks (P.classifier q)) j)
        (St.suffix-rank (P.ranks (P.classifier q)) (P.tail-rank (P.classifier q)) (fsuc j))
        (annotate-agrees (P.domain (P.classifier q) j) xs i)
        (annotate-agrees (P.family (P.classifier q) j) xs i) (annotate-agrees q xs i) x))) out))
  (work-bound {n = n} {r = suc (suc r)} {s = s} {h = h} (P.domain (P.classifier q) j) xs (L.domain-bound (P.classifier q) j cb) smaller ls hs)
  (work-bound {n = n} {r = suc (suc r)} {s = s} {h = h} (P.family (P.classifier q) j) xs (L.family-bound (P.classifier q) j cb) smaller ls hs)
  (work-bound {n = n} {r = suc (suc r)} {s = s} {h = h} q xs (L.head-monotone q (2 , refl) pq) smaller ls hs)
  where
  cb = L.classifier-bound q pq
  smaller : P.length xs · 2 + suc (suc r) ≤ s
  smaller = subst (_≤ s) (sym (room-step (P.length xs) r)) room

-- Hide only the instrumented worker during downstream proof conversion.
-- Its output/cost specification and actual execution are unchanged.
abstract
  annotated : P.Head → P.Arguments n → Costed (T.Code n)
  annotated {n = n} q xs = measured (P.extract (T.atom (P.label q)) (value result))
    (suc (Payload.size {n = n} (T.atom (P.label q))) + work result)
    where
    result : Costed (Maybe (T.Code n))
    result = annotate q xs

  annotated-agrees : (q : P.Head) (xs : P.Arguments n) → value (annotated q xs) ≡ P.annotated q xs
  annotated-agrees q xs = cong (P.extract (T.atom (P.label q))) (annotate-agrees q xs)

  annotated-work-bound : (q : P.Head) (xs : P.Arguments n)
    → L.HeadBound r q → P.length xs · 2 + r ≤ s → L.ArgumentsBound s xs → H.ArgumentsBound xs h
    → work (annotated q xs) ≤ suc (Payload.node-bound s n) + budget n s h (P.length xs)
  annotated-work-bound {n = n} {r = r} {s = s} {h = h} q xs pq room ls hs = ≤-+-≤
    (suc-≤-suc (subst (Payload.size {n = n} (T.atom (P.label q)) ≤_) (one (Payload.node-bound s n))
      (Payload.size-bound (T.atom (P.label q))
        (L.label-bound q (L.head-monotone q (≤-trans ≤SumRight room) pq)))))
    (work-bound {n = n} {r = r} {s = s} {h = h} q xs pq room ls hs)


budget-monotone : (n s : Nat) {h h′ l l′ : Nat} → h ≤ h′ → l ≤ l′
  → budget n s h l ≤ budget n s h′ l′
budget-monotone n s {h} {h′} {l} {l′} ph pl = B.product-monotone
  (≤-+-≤ (suc-≤-suc pl) (B.product-monotone
    {a = Payload.node-bound s n} {b = Payload.node-bound s n}
    {c = 5 ^ suc (l + h)} {e = 5 ^ suc (l′ + h′)} ≤-refl
    (B.power-exponent-monotone 5 (4 , refl) (suc-≤-suc (≤-+-≤ pl ph)))))
  (B.power-exponent-monotone 4 (3 , refl) (suc-≤-suc pl))
