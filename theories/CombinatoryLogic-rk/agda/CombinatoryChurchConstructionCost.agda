{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchConstructionCost where

-- Ghost work recurrences for the proof-free Church encoder. Counter evaluation
-- is not charged. Rank arithmetic uses the same word-operation convention as
-- CompilerCost; every copied output tree includes unary literal/index payloads.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BinderFreeCore using (Ty; ι; _⇒_)
open import Cubical.Data.Nat using (_+_; _·_; _^_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import SKSource as L
import SKSourceEquality as View
import CatalogueStages as St
import CatalogueBasis as Basis
import CatalogueRankBounds as Ranks
import CombinatoryAnnotatedCode as A
import CombinatoryPrefixReannotation as P
import CombinatoryPrefixCost as Prefix
import CombinatoryCompilerCost as Compiler
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryChurchEncoding as C
import CombinatoryChurchSurface as Surface
import CombinatoryChurchHeights as H
import CombinatoryChurchLevels as Levels
import CombinatoryCodeLevels as CodeLevels
import CombinatoryCodeHeight as Height
import CombinatoryCodeSize
import CombinatoryCodePayload as Payload
import CombinatoryFullMeasure as Full
import FiniteBounds as Bound
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

type-nodes : Ty → Nat
type-nodes ι = 1
type-nodes (D ⇒ E) = suc (type-nodes D + type-nodes E)

-- One rank calculation recursively visits this binary simple-type tree.
order-work : Ty → Nat
order-work = type-nodes

mutual
  simple-work : Ty → Fin n → Nat
  simple-work ι o = Payload.size (T.var o)
  simple-work (D ⇒ E) o = suc (order-work D + (order-work E +
    (simple-work D o + (family-work D E o + Prefix.work
      (Prefix.annotated (P.original (Basis.P (C.order D) (C.order E)))
        (P.snoc (P.snoc P.empty (C.simple D o)) (C.family D E o)))))))

  family-work : Ty → Ty → Fin n → Nat
  family-work D E o = suc (order-work D + (order-work E +
    (simple-work D o + (simple-work E o + Prefix.work
      (Compiler.constant zero (C.order D) (T.universe (C.order E)) (C.simple D o) (C.simple E o))))))

-- Reindexing traverses every constructor and materializes the shifted tree;
-- its per-variable successor action is included in the constructor charge.
shift-work : T.Code n → Nat
shift-work t = Full.size t + Payload.size (T.rename fsuc t)

declaration-work : (Γ : L.Con) → Fin (suc (L.length Γ)) → Nat
declaration-work L.ε i = St.fin-cases (λ _ → Nat) i 4 (λ ())
declaration-work (Γ L.▻ D) i = St.fin-cases (λ _ → Nat) i
  (1 + (order-work D + (suc (L.length Γ) +
    (simple-work D (C.ground-index Γ) + shift-work (C.simple D (C.ground-index Γ))))))
  (λ j → 1 + (2 · declaration-work Γ j + shift-work (snd (C.declarations Γ j))))

apparent-work : (Γ : L.Con) → View.View (L.length Γ) → Nat
apparent-work Γ (View.slot i) = suc (St.index i + type-nodes (fst (View.variableAt Γ i)))
apparent-work Γ (View.literal i) = 1
apparent-work Γ (View.lambda D b) = suc (type-nodes (View.apparent Γ (View.lambda D b)) + apparent-work (Γ L.▻ D) b)
apparent-work Γ (View.apply f x) = suc (type-nodes (View.apparent Γ (View.apply f x)) + apparent-work Γ f)

applied-work : (Γ : L.Con) → Ty → T.Code (suc (L.length Γ)) → T.Code (suc (L.length Γ)) → Nat
applied-work Γ F f x = order-work D + (order-work E + (2 · suc (L.length Γ) +
  (simple-work D (C.ground-index Γ) + (family-work D E (C.ground-index Γ) +
    Payload.size (Surface.applied Γ F f x)))))
  where D = Surface.domain F
        E = Surface.codomain F

encode-work : (Γ : L.Con) → View.View (L.length Γ) → Nat
encode-work Γ (View.slot i) = suc (St.index i + Payload.size (T.var (Surface.include i)))
encode-work Γ (View.literal i) = Payload.size {n = suc (L.length Γ)} (T.universe i)
encode-work Γ (View.lambda D b) = 1 + (order-work D + (suc (L.length Γ) +
  (simple-work D (C.ground-index Γ) + (encode-work (Γ L.▻ D) b +
    Compiler.compile-work (C.declarations Γ) (declaration-work Γ) (C.order D)
      (C.simple D (C.ground-index Γ)) (Surface.encode (Γ L.▻ D) b)))))
encode-work Γ (View.apply f x) = 1 + (apparent-work Γ f +
  (encode-work Γ f + (encode-work Γ x + applied-work Γ (View.apparent Γ f) (Surface.encode Γ f) (Surface.encode Γ x))))

close-work : View.View zero → Nat
close-work t = 1 + (encode-work L.ε t + Compiler.compile-work Atoms.empty (λ ()) zero
  (T.universe zero) (Surface.encode L.ε t))

close : View.View zero → Prefix.Costed (T.Code zero)
close t = Prefix.measured (Surface.close t) (close-work t)
close-agrees : (t : View.View zero) → Prefix.value (close t) ≡ Surface.close t
close-agrees t = refl

private
  positive : (d : Nat) → 1 ≤ 3 ^ d
  positive zero = ≤-refl
  positive (suc d) = Bound.product-monotone {a = 1} {b = 3} {c = 1} {e = 3 ^ d} (2 , refl) (positive d)
  three : (b : Nat) → b + (b + b) ≡ 3 · b
  three b = solveℕ!

type-nodes-height : (D : Ty) → type-nodes D ≤ 3 ^ suc (H.type-height D)
type-nodes-height ι = 2 , refl
type-nodes-height (D ⇒ E) = subst (type-nodes (D ⇒ E) ≤_) (three (3 ^ suc M))
  (≤-+-≤ (positive (suc M)) (≤-+-≤ (raise D (Height.max-left (H.type-height D) (H.type-height E)))
    (raise E (Height.max-right (H.type-height D) (H.type-height E)))))
  where
  M = max (H.type-height D) (H.type-height E)
  raise : (F : Ty) → H.type-height F ≤ M → type-nodes F ≤ 3 ^ suc M
  raise F p = ≤-trans (type-nodes-height F) (Bound.power-exponent-monotone 3 (2 , refl) (suc-≤-suc p))

private
  ten : (N : Nat) → N ≤ N · 10
  ten N = N · 9 , solveℕ!
  simple-height-at : (D : Ty) (o : Fin n) {N : Nat} → H.type-height D ≤ N
    → Height.height (C.simple D o) ≤ N · 5
  simple-height-at D o hd = ≤-trans (H.simple-height D o) (≤-·k hd)
  simple-levels-at : (D : Ty) (o : Fin n) {N : Nat} → H.type-height D ≤ N
    → CodeLevels.Levels (N · 10) (C.simple D o)
  simple-levels-at D o hd = CodeLevels.levels-monotone (C.simple D o) (≤-·k hd) (Levels.simple-levels D o)

  constant-cost : (N : Nat) (D E : Ty) (o : Fin n)
    → H.type-height D ≤ N → H.type-height E ≤ N
    → Prefix.work (Compiler.constant zero (C.order D) (T.universe (C.order E)) (C.simple D o) (C.simple E o))
      ≤ Compiler.prefix-rate n (N · 10) (3 + N · 5)
  constant-cost {n = n} N D E o hd he = Compiler.prefix-bound {n = n} {r = N · 10} {h = 3 + N · 5}
    (P.original (Basis.K zero (C.order D)))
    (P.snoc (P.snoc (P.snoc P.empty (T.universe (C.order E))) (C.simple D o)) (C.simple E o))
    (zero-≤ , ≤-trans (Levels.order-height D) (≤-trans hd (ten N))) (4 , refl)
    (((tt , ≤-trans (Levels.order-height E) (≤-trans he (≤-trans (ten N) (10 , refl))))
      , CodeLevels.levels-monotone (C.simple D o) (10 , refl) (simple-levels-at D o hd))
      , CodeLevels.levels-monotone (C.simple E o) (10 , refl) (simple-levels-at E o he))
    (((tt , zero-≤) , ≤-trans (simple-height-at D o hd) ≤SumRight)
      , ≤-trans (simple-height-at E o he) ≤SumRight) (2 , refl)

  product-cost : (N : Nat) (D E : Ty) (o : Fin n)
    → H.type-height D ≤ N → H.type-height E ≤ N
    → Prefix.work (Prefix.annotated (P.original (Basis.P (C.order D) (C.order E)))
        (P.snoc (P.snoc P.empty (C.simple D o)) (C.family D E o)))
      ≤ Compiler.prefix-rate n (N · 10) (3 + N · 5)
  product-cost {n = n} N D E o hd he = Compiler.prefix-bound {n = n} {r = N · 10} {h = 3 + N · 5}
    (P.original (Basis.P (C.order D) (C.order E)))
    (P.snoc (P.snoc P.empty (C.simple D o)) (C.family D E o))
    (≤-trans (Levels.order-height D) (≤-trans hd (ten N)) ,
      ≤-trans (Levels.order-height E) (≤-trans he (ten N))) (6 , refl)
    ((tt , CodeLevels.levels-monotone (C.simple D o) (10 , refl) (simple-levels-at D o hd))
      , CodeLevels.levels-monotone (C.family D E o) (4 , refl) (Levels.family-levels D E o hd he))
    ((tt , ≤-trans (simple-height-at D o hd) ≤SumRight)
      , H.constant-height (C.order D) (C.order E) (C.simple D o) (C.simple E o)
          (simple-height-at D o hd) (simple-height-at E o he)) (3 , refl)

-- Fixed type-height budget. Three recursive simple-type constructions occur
-- at an arrow: its domain is materialized twice by the existing code.
type-local : Nat → Nat → Nat
type-local n N = (n + 4) + (4 · 3 ^ suc N + 2 · Compiler.prefix-rate n (N · 10) (3 + N · 5))
type-budget : Nat → Nat → Nat → Nat
type-budget n N d = type-local n N · 4 ^ suc d

private
  local : Ty → Ty → Fin n → Nat
  local D E o = 2 + (2 · type-nodes D + (2 · type-nodes E +
    (Prefix.work (Compiler.constant zero (C.order D) (T.universe (C.order E)) (C.simple D o) (C.simple E o)) +
      Prefix.work (Prefix.annotated (P.original (Basis.P (C.order D) (C.order E)))
        (P.snoc (P.snoc P.empty (C.simple D o)) (C.family D E o))))))
  expose : (d e u v k p : Nat) → suc (d + (e + (u + (suc (d + (e + (u + (v + k)))) + p))))
    ≡ (2 + (2 · d + (2 · e + (k + p)))) + (u + (u + v))
  expose d e u v k p = solveℕ!

  local-bound : (N : Nat) (D E : Ty) (o : Fin n)
    → H.type-height D ≤ N → H.type-height E ≤ N → local D E o ≤ type-local n N
  local-bound {n = n} N D E o hd he = subst (local D E o ≤_) (collect n (3 ^ suc N) (Compiler.prefix-rate n (N · 10) (3 + N · 5)))
    (≤-+-≤ (padding n) (≤-+-≤ (Bound.product-monotone {a = 2} {b = 2} ≤-refl (node D hd))
      (≤-+-≤ (Bound.product-monotone {a = 2} {b = 2} ≤-refl (node E he))
        (≤-+-≤ (constant-cost N D E o hd he) (product-cost N D E o hd he)))))
    where
    padding : (n : Nat) → 2 ≤ n + 4
    padding n = n + 2 , solveℕ!
    collect : (n v p : Nat) → (n + 4) + (2 · v + (2 · v + (p + p))) ≡ (n + 4) + (4 · v + 2 · p)
    collect n v p = solveℕ!
    node : (F : Ty) → H.type-height F ≤ N → type-nodes F ≤ 3 ^ suc N
    node F hf = ≤-trans (type-nodes-height F) (Bound.power-exponent-monotone 3 (2 , refl) (suc-≤-suc hf))

  four-positive : (d : Nat) → 1 ≤ 4 ^ d
  four-positive zero = ≤-refl
  four-positive (suc d) = Bound.product-monotone {a = 1} {b = 4} {c = 1} {e = 4 ^ d} (3 , refl) (four-positive d)
  times-one : (v : Nat) → v · 1 ≡ v
  times-one v = solveℕ!
  local-in-budget : (n N d : Nat) → type-local n N ≤ type-budget n N d
  local-in-budget n N d = subst (_≤ type-budget n N d) (times-one (type-local n N))
    (Bound.product-monotone {a = type-local n N} {b = type-local n N}
      {c = 1} {e = 4 ^ suc d} ≤-refl (four-positive (suc d)))
  four : (v p : Nat) → v · p + (v · p + (v · p + v · p)) ≡ v · (4 · p)
  four v p = solveℕ!

simple-work-bound : (N : Nat) (D : Ty) (o : Fin n) → H.type-height D ≤ N
  → simple-work D o ≤ type-budget n N (H.type-height D)
simple-work-bound {n = n} N ι o hd = ≤-trans
  (≤-trans (suc-≤-suc (Ranks.index-bound o)) (≤-trans (padding n) ≤SumLeft))
  (local-in-budget n N zero)
  where
  padding : (n : Nat) → suc n ≤ n + 4
  padding n = 3 , solveℕ!
simple-work-bound {n = n} N (D ⇒ E) o hd =
  subst (_≤ type-budget n N (suc M))
    (sym (expose (type-nodes D) (type-nodes E) (simple-work D o) (simple-work E o)
      (Prefix.work (Compiler.constant zero (C.order D) (T.universe (C.order E)) (C.simple D o) (C.simple E o)))
      (Prefix.work (Prefix.annotated (P.original (Basis.P (C.order D) (C.order E)))
        (P.snoc (P.snoc P.empty (C.simple D o)) (C.family D E o))))))
    (subst (local D E o + (simple-work D o + (simple-work D o + simple-work E o)) ≤_)
      (four (type-local n N) (4 ^ suc M))
      (≤-+-≤ (≤-trans (local-bound N D E o dN eN) (local-in-budget n N M))
        (≤-+-≤ d-cost (≤-+-≤ d-cost e-cost))))
  where
  M = max (H.type-height D) (H.type-height E)
  dM = Height.max-left (H.type-height D) (H.type-height E)
  eM = Height.max-right (H.type-height D) (H.type-height E)
  dN = ≤-trans (≤-trans dM ≤-sucℕ) hd
  eN = ≤-trans (≤-trans eM ≤-sucℕ) hd
  raise : (F : Ty) → H.type-height F ≤ M
    → simple-work F o ≤ type-budget n N (H.type-height F) → simple-work F o ≤ type-budget n N M
  raise F hf p = ≤-trans p
    (Bound.product-monotone {a = type-local n N} {b = type-local n N} ≤-refl
      (Bound.power-exponent-monotone 4 (3 , refl) (suc-≤-suc hf)))
  d-cost = raise D dM (simple-work-bound N D o dN)
  e-cost = raise E eM (simple-work-bound N E o eN)

private
  transport-≤ : {a b c d : Nat} → a ≡ b → c ≡ d → b ≤ d → a ≤ c
  transport-≤ {a} {d = d} p q h = subst (a ≤_) (sym q) (subst (_≤ d) (sym p) h)
  prefix-affine : (a b p q : Nat) → a ≤ b
    → suc a + (6 + a · p) · q ≤ suc b + (6 + b · p) · q
  prefix-affine a b p q ab = ≤-+-≤ (suc-≤-suc ab)
    (≤-·k {m = 6 + a · p} {n = 6 + b · p} {k = q}
      (≤-k+ {m = a · p} {n = b · p} {k = 6} (≤-·k {m = a} {n = b} {k = p} ab)))
  node-monotone : (r : Nat) {n m : Nat} → n ≤ m → Payload.node-bound r n ≤ Payload.node-bound r m
  node-monotone r nm = ≤-k+ {k = 32} (≤-k+ {k = 4 · r} nm)
  prefix-context-monotone : (r h : Nat) {n m : Nat} → n ≤ m
    → Compiler.prefix-rate n r h ≤ Compiler.prefix-rate m r h
  prefix-context-monotone r h {n} {m} nm = transport-≤
    (Compiler.prefix-rate-formula n r h) (Compiler.prefix-rate-formula m r h)
    (prefix-affine (Payload.node-bound (10 + r) n) (Payload.node-bound (10 + r) m)
      (5 ^ (6 + h)) (4 ^ 6) (node-monotone (10 + r) nm))
  type-context-monotone : (N d : Nat) {n m : Nat} → n ≤ m
    → type-budget n N d ≤ type-budget m N d
  type-context-monotone N d {n} {m} nm = ≤-·k {k = 4 ^ suc d} (≤-+-≤ (≤-+k {k = 4} nm)
    (≤-k+ {k = 4 · 3 ^ suc N} (Bound.product-monotone {a = 2} {b = 2} ≤-refl (prefix-context-monotone (N · 10) (3 + N · 5) nm))))
  type-depth-monotone : (n N : Nat) {d e : Nat} → d ≤ e → type-budget n N d ≤ type-budget n N e
  type-depth-monotone n N de = Bound.product-monotone {a = type-local n N} {b = type-local n N}
    ≤-refl (Bound.power-exponent-monotone 4 (3 , refl) (suc-≤-suc de))

simple-uniform : (N : Nat) (D : Ty) (o : Fin n) → n ≤ suc N → H.type-height D ≤ N
  → simple-work D o ≤ type-budget (suc N) N N
simple-uniform {n = n} N D o nn hd = ≤-trans (simple-work-bound N D o hd)
  (≤-trans (type-context-monotone N (H.type-height D) nn) (type-depth-monotone (suc N) N hd))

shift-budget : Nat → Nat
shift-budget N = 5 ^ suc (N · 5) + Payload.node-bound (N · 10) (suc (suc N)) · 5 ^ suc (N · 5)

shift-work-bound : (N : Nat) (t : T.Code n) → n ≤ suc N
  → CodeLevels.Levels (N · 10) t → Height.height t ≤ N · 5
  → shift-work t ≤ shift-budget N
shift-work-bound {n = n} N t nn pt ht = ≤-+-≤ nodes
  (≤-trans (Payload.size-bound (T.rename fsuc t) (CodeLevels.rename-levels fsuc t pt))
    (Bound.product-monotone (node-monotone (N · 10) (suc-≤-suc nn))
      (subst (_≤ 5 ^ suc (N · 5)) (sym (Full.rename-size fsuc t)) nodes)))
  where
  nodes : Full.size t ≤ 5 ^ suc (N · 5)
  nodes = ≤-trans (CombinatoryCodeSize.size-height t)
    (Bound.power-exponent-monotone 5 (4 , refl) (suc-≤-suc ht))

-- Declaration lookup includes reconstruction and all enclosing shifts.
-- The two occurrences of the recursive callback in the original extension
-- are both charged, without assuming sharing of their result.
declaration-local : Nat → Nat
declaration-local N = 4 + (3 ^ suc N + (suc N + (type-budget (suc N) N N + shift-budget N)))
declaration-budget : Nat → Nat → Nat
declaration-budget N l = declaration-local N · 3 ^ suc l

private
  declaration-within : (N l : Nat) → declaration-local N ≤ declaration-budget N l
  declaration-within N l = subst (_≤ declaration-budget N l) (times-one (declaration-local N))
    (Bound.product-monotone {a = declaration-local N} {b = declaration-local N}
      {c = 1} {e = 3 ^ suc l} ≤-refl (positive (suc l)))
  node-at : (N : Nat) (D : Ty) → H.type-height D ≤ N → type-nodes D ≤ 3 ^ suc N
  node-at N D hd = ≤-trans (type-nodes-height D) (Bound.power-exponent-monotone 3 (2 , refl) (suc-≤-suc hd))
  declaration-shift : (N : Nat) (Γ : L.Con) (i : Fin (suc (L.length Γ)))
    → H.context-height Γ ≤ N → L.length Γ ≤ N
    → shift-work (snd (C.declarations Γ i)) ≤ shift-budget N
  declaration-shift N Γ i ch le = shift-work-bound N (snd (C.declarations Γ i)) (suc-≤-suc le)
    (CodeLevels.levels-monotone (snd (C.declarations Γ i)) (≤-·k ch) (snd (Levels.declarations-levels Γ i)))
    (≤-trans (H.declarations-height Γ i) (≤-·k ch))
  tail-padding : (a b c d : Nat) → 1 + d ≤ 4 + (a + (b + (c + d)))
  tail-padding a b c d = 3 + (a + (b + c)) , solveℕ!
  tail-reorder : (a b : Nat) → 1 + (2 · a + b) ≡ (1 + b) + (a + a)
  tail-reorder a b = solveℕ!
  triple : (v p : Nat) → v · p + (v · p + v · p) ≡ v · (3 · p)
  triple v p = solveℕ!

declaration-work-bound : (N : Nat) (Γ : L.Con) (i : Fin (suc (L.length Γ)))
  → H.context-height Γ ≤ N → L.length Γ ≤ N
  → declaration-work Γ i ≤ declaration-budget N (L.length Γ)
declaration-work-bound N L.ε i ch le = St.fin-cases
  (λ i → declaration-work L.ε i ≤ declaration-budget N zero) i
  (≤-trans ≤SumLeft (declaration-within N zero)) (λ ())
declaration-work-bound N (Γ L.▻ D) i ch le = St.fin-cases
  (λ i → declaration-work (Γ L.▻ D) i ≤ declaration-budget N (suc (L.length Γ))) i
  (≤-trans (≤-+-≤ {m = 1} {n = 4} (3 , refl) (≤-+-≤ (node-at N D dN)
    (≤-+-≤ (suc-≤-suc parent-length)
      (≤-+-≤ (simple-uniform N D (C.ground-index Γ) (suc-≤-suc parent-length) dN)
        (shift-work-bound N (C.simple D (C.ground-index Γ)) (suc-≤-suc parent-length)
          (simple-levels-at D (C.ground-index Γ) dN) (simple-height-at D (C.ground-index Γ) dN))))))
    (declaration-within N (suc (L.length Γ))))
  tail-bound
  where
  dN : H.type-height D ≤ N
  dN = ≤-trans (Height.max-right (H.context-height Γ) (H.type-height D)) ch
  parent-height : H.context-height Γ ≤ N
  parent-height = ≤-trans (Height.max-left (H.context-height Γ) (H.type-height D)) ch
  parent-length : L.length Γ ≤ N
  parent-length = ≤-trans ≤-sucℕ le
  tail-bound : (j : Fin (suc (L.length Γ)))
    → 1 + (2 · declaration-work Γ j + shift-work (snd (C.declarations Γ j)))
      ≤ declaration-budget N (suc (L.length Γ))
  tail-bound j = subst (_≤ declaration-budget N (suc (L.length Γ)))
    (sym (tail-reorder (declaration-work Γ j) (shift-work (snd (C.declarations Γ j)))))
    (subst ((1 + shift-work (snd (C.declarations Γ j))) + (declaration-work Γ j + declaration-work Γ j) ≤_)
      (triple (declaration-local N) (3 ^ suc (L.length Γ)))
      (≤-+-≤ (≤-trans local-tail (declaration-within N (L.length Γ))) (≤-+-≤ rec rec)))
    where
    rec : declaration-work Γ j ≤ declaration-budget N (L.length Γ)
    rec = declaration-work-bound N Γ j parent-height parent-length
    local-tail : 1 + shift-work (snd (C.declarations Γ j)) ≤ declaration-local N
    local-tail = ≤-trans (suc-≤-suc (declaration-shift N Γ j parent-height parent-length))
      (tail-padding (3 ^ suc N) (suc N) (type-budget (suc N) N N) (shift-budget N))

input-budget : (Γ : L.Con) → View.View (L.length Γ) → Nat
input-budget Γ t = (H.context-height Γ + H.weight t) + L.length Γ

private
  budget-lambda : (Γ : L.Con) (D : Ty) (b : View.View (suc (L.length Γ)))
    → input-budget (Γ L.▻ D) b ≤ input-budget Γ (View.lambda D b)
  budget-lambda Γ D b = subst (input-budget (Γ L.▻ D) b ≤_)
    (rearrange (H.context-height Γ) (H.type-height D) (H.weight b) (L.length Γ))
    (≤-+k (≤-+k (H.max-sum (H.context-height Γ) (H.type-height D))))
    where
    rearrange : (a b c d : Nat) → ((a + b) + c) + suc d ≡ (a + suc (b + c)) + d
    rearrange a b c d = solveℕ!
  budget-left : (Γ : L.Con) (f x : View.View (L.length Γ))
    → input-budget Γ f ≤ input-budget Γ (View.apply f x)
  budget-left Γ f x = ≤-+k {k = L.length Γ} (≤-k+ {k = H.context-height Γ}
    (≤-trans (≤SumLeft {n = H.weight f} {k = H.weight x}) ≤-sucℕ))
  budget-right : (Γ : L.Con) (f x : View.View (L.length Γ))
    → input-budget Γ x ≤ input-budget Γ (View.apply f x)
  budget-right Γ f x = ≤-+k {k = L.length Γ} (≤-k+ {k = H.context-height Γ}
    (≤-trans (≤SumRight {n = H.weight x} {k = H.weight f}) ≤-sucℕ))
  apparent-node-bound : (N : Nat) (Γ : L.Con) (t : View.View (L.length Γ))
    → input-budget Γ t ≤ N → type-nodes (View.apparent Γ t) ≤ 3 ^ suc N
  apparent-node-bound N Γ t p = node-at N (View.apparent Γ t)
    (≤-trans (H.apparent-height Γ t) (≤-trans ≤SumLeft p))

apparent-local : Nat → Nat
apparent-local N = suc (N + 3 ^ suc N)

private
  count-step : (v k : Nat) → v + v · k ≡ v · suc k
  count-step v k = solveℕ!
  apparent-step : (N w c t : Nat) → c ≤ apparent-local N → t ≤ apparent-local N · w
    → c + t ≤ apparent-local N · suc w
  apparent-step N w c t pc pt = subst (c + t ≤_) (count-step (apparent-local N) w) (≤-+-≤ pc pt)

apparent-work-bound : (N : Nat) (Γ : L.Con) (t : View.View (L.length Γ))
  → input-budget Γ t ≤ N → apparent-work Γ t ≤ apparent-local N · H.weight t
apparent-work-bound N Γ (View.slot i) p = subst (apparent-work Γ (View.slot i) ≤_) (sym (times-one (apparent-local N)))
  (suc-≤-suc (≤-+-≤ (≤-trans (≤-trans ≤-sucℕ (Ranks.index-bound i)) (≤-trans ≤SumRight p))
    (apparent-node-bound N Γ (View.slot i) p)))
apparent-work-bound N Γ (View.literal i) p = subst (1 ≤_) (sym (times-one (apparent-local N))) (suc-≤-suc zero-≤)
apparent-work-bound N Γ (View.lambda D b) p = ≤-trans
  (apparent-step N (H.weight b) (suc (type-nodes (View.apparent Γ (View.lambda D b))))
    (apparent-work (Γ L.▻ D) b)
    (suc-≤-suc (≤-trans (apparent-node-bound N Γ (View.lambda D b) p) (≤SumRight {n = 3 ^ suc N} {k = N})))
    (apparent-work-bound N (Γ L.▻ D) b (≤-trans (budget-lambda Γ D b) p)))
  (Bound.product-monotone {a = apparent-local N} {b = apparent-local N} ≤-refl (suc-≤-suc ≤SumRight))
apparent-work-bound N Γ (View.apply f x) p = ≤-trans
  (apparent-step N (H.weight f) (suc (type-nodes (View.apparent Γ (View.apply f x))))
    (apparent-work Γ f)
    (suc-≤-suc (≤-trans (apparent-node-bound N Γ (View.apply f x) p) (≤SumRight {n = 3 ^ suc N} {k = N})))
    (apparent-work-bound N Γ f (≤-trans (budget-left Γ f x) p)))
  (Bound.product-monotone {a = apparent-local N} {b = apparent-local N} ≤-refl (suc-≤-suc ≤SumLeft))

family-budget : Nat → Nat
family-budget N = 1 + (3 ^ suc N + (3 ^ suc N +
  (type-budget (suc N) N N + (type-budget (suc N) N N + Compiler.prefix-rate (suc N) (N · 10) (3 + N · 5)))))

family-work-bound : (N : Nat) (D E : Ty) (o : Fin n)
  → n ≤ suc N → H.type-height D ≤ N → H.type-height E ≤ N
  → family-work D E o ≤ family-budget N
family-work-bound N D E o nn hd he = suc-≤-suc (≤-+-≤ (node-at N D hd) (≤-+-≤ (node-at N E he)
  (≤-+-≤ (simple-uniform N D o nn hd) (≤-+-≤ (simple-uniform N E o nn he)
    (≤-trans (constant-cost N D E o hd he) (prefix-context-monotone (N · 10) (3 + N · 5) nn))))))

-- All recursive source calls share this ONE original-input budget.
code-height-budget : Nat → Nat
code-height-budget N = 8 ^ suc N
code-size-budget : Nat → Nat
code-size-budget N = 5 ^ suc (code-height-budget N)
code-payload-budget : Nat → Nat
code-payload-budget N = Payload.node-bound (N · 10) (suc N) · code-size-budget N

private
  input-sum : (Γ : L.Con) (t : View.View (L.length Γ)) {N : Nat}
    → input-budget Γ t ≤ N → H.context-height Γ + H.weight t ≤ N
  input-sum Γ t p = ≤-trans (≤SumLeft {n = H.context-height Γ + H.weight t} {k = L.length Γ}) p
  input-context : (Γ : L.Con) (t : View.View (L.length Γ)) {N : Nat}
    → input-budget Γ t ≤ N → H.context-height Γ ≤ N
  input-context Γ t p = ≤-trans (≤SumLeft {n = H.context-height Γ} {k = H.weight t}) (input-sum Γ t p)
  input-length : (Γ : L.Con) (t : View.View (L.length Γ)) {N : Nat}
    → input-budget Γ t ≤ N → L.length Γ ≤ N
  input-length Γ t p = ≤-trans ≤SumRight p
  input-weight : (Γ : L.Con) (t : View.View (L.length Γ)) {N : Nat}
    → input-budget Γ t ≤ N → H.weight t ≤ N
  input-weight Γ t p = ≤-trans (≤SumRight {n = H.weight t} {k = H.context-height Γ}) (input-sum Γ t p)

  encode-height-at : (N : Nat) (Γ : L.Con) (t : View.View (L.length Γ))
    → input-budget Γ t ≤ N → Height.height (Surface.encode Γ t) ≤ code-height-budget N
  encode-height-at N Γ t p = ≤-trans (H.encode-height Γ t)
    (Bound.power-exponent-monotone 8 (7 , refl) (suc-≤-suc (input-sum Γ t p)))
  encode-size-at : (N : Nat) (Γ : L.Con) (t : View.View (L.length Γ))
    → input-budget Γ t ≤ N → Full.size (Surface.encode Γ t) ≤ code-size-budget N
  encode-size-at N Γ t p = ≤-trans (CombinatoryCodeSize.size-height (Surface.encode Γ t))
    (Bound.power-exponent-monotone 5 (4 , refl) (suc-≤-suc (encode-height-at N Γ t p)))
  encode-levels-at : (N : Nat) {Γ : L.Con} {D : Ty} {t : L.Source Γ D} → C.Pure t
    → input-budget Γ (View.forget t) ≤ N → CodeLevels.Levels (N · 10) (Surface.encode Γ (View.forget t))
  encode-levels-at N {Γ} {t = t} pure p = subst (CodeLevels.Levels (N · 10)) (sym (Surface.agrees t))
    (CodeLevels.levels-monotone (C.encode t) (≤-·k {k = 10} (input-sum Γ (View.forget t) p)) (Levels.encode-levels pure))

encode-payload-at : (N : Nat) {Γ : L.Con} {D : Ty} {t : L.Source Γ D} → C.Pure t
  → input-budget Γ (View.forget t) ≤ N → Payload.size (Surface.encode Γ (View.forget t)) ≤ code-payload-budget N
encode-payload-at N {Γ} {t = t} pure p = ≤-trans
  (Payload.size-bound (Surface.encode Γ (View.forget t)) (encode-levels-at N pure p))
  (Bound.product-monotone (node-monotone (N · 10) (suc-≤-suc (input-length Γ (View.forget t) p)))
    (encode-size-at N Γ (View.forget t) p))

private
  declaration-at : (N : Nat) (Γ : L.Con) (i : Fin (suc (L.length Γ)))
    → H.context-height Γ ≤ N → L.length Γ ≤ N → declaration-work Γ i ≤ declaration-budget N N
  declaration-at N Γ i ch le = ≤-trans (declaration-work-bound N Γ i ch le)
    (Bound.product-monotone {a = declaration-local N} {b = declaration-local N} ≤-refl
      (Bound.power-exponent-monotone 3 (2 , refl) (suc-≤-suc le)))

compiler-height-budget : Nat → Nat
compiler-height-budget N = Height.compiler-bound (N · 5) (code-height-budget N)
compiler-work-budget : Nat → Nat
compiler-work-budget N = Compiler.rate (suc N) (N · 10) (compiler-height-budget N) (declaration-budget N N) · code-size-budget N

private
  compiler-context-monotone : (r h w : Nat) {n m : Nat} → n ≤ m
    → Compiler.rate n r h w ≤ Compiler.rate m r h w
  compiler-context-monotone r h w nm = ≤-k+ {k = suc (w + Payload.node-bound (10 + r) zero)}
    (prefix-context-monotone r h nm)

  compiler-at : (N : Nat) (Γ : Bracket.Context n) (lookup : Fin n → Nat)
    (a : Nat) (D : T.Code n) (t : T.Code (suc n))
    → n ≤ suc N → a ≤ N · 10 → CodeLevels.Levels (N · 10) D
    → (∀ i → (fst (Γ i) ≤ N · 10) × CodeLevels.Levels (N · 10) (snd (Γ i)))
    → CodeLevels.Levels (N · 10) t → Height.height D ≤ N · 5
    → (∀ i → Height.height (snd (Γ i)) ≤ N · 5)
    → (∀ i → lookup i ≤ declaration-budget N N)
    → Height.height t ≤ code-height-budget N
    → Compiler.compile-work Γ lookup a D t ≤ compiler-work-budget N
  compiler-at {n = n} N Γ lookup a D t nn pa pD pΓ pt hD hΓ lw ht = ≤-trans
    (Compiler.compile-work-bound {n = n} {r = N · 10} {h = compiler-height-budget N}
      {w = declaration-budget N N} {H = N · 5} Γ lookup a D t pa pD pΓ pt hD hΓ lw
      (≤-+k {k = 3 + N · 5} (≤-·k {k = 5} ht)))
    (Bound.product-monotone (compiler-context-monotone (N · 10) (compiler-height-budget N) (declaration-budget N N) nn)
      (≤-trans (CombinatoryCodeSize.size-height t)
        (Bound.power-exponent-monotone 5 (4 , refl) (suc-≤-suc ht))))

  declaration-fields : (N : Nat) (Γ : L.Con) → H.context-height Γ ≤ N
    → (i : Fin (suc (L.length Γ)))
    → (fst (C.declarations Γ i) ≤ N · 10) × CodeLevels.Levels (N · 10) (snd (C.declarations Γ i))
  declaration-fields N Γ ch i = ≤-trans (fst (Levels.declarations-levels Γ i)) (≤-·k ch) ,
    CodeLevels.levels-monotone (snd (C.declarations Γ i)) (≤-·k ch) (snd (Levels.declarations-levels Γ i))

  lambda-domain : (N : Nat) (Γ : L.Con) (D : Ty) (b : View.View (suc (L.length Γ)))
    → input-budget Γ (View.lambda D b) ≤ N → H.type-height D ≤ N
  lambda-domain N Γ D b p = ≤-trans (Height.max-right (H.context-height Γ) (H.type-height D))
    (input-context (Γ L.▻ D) b (≤-trans (budget-lambda Γ D b) p))

lambda-compiler-bound : (N : Nat) {Γ : L.Con} {D E : Ty} {b : L.Source (Γ L.▻ D) E} → C.Pure b
  → input-budget Γ (View.lambda D (View.forget b)) ≤ N
  → Compiler.compile-work (C.declarations Γ) (declaration-work Γ) (C.order D)
      (C.simple D (C.ground-index Γ)) (Surface.encode (Γ L.▻ D) (View.forget b)) ≤ compiler-work-budget N
lambda-compiler-bound N {Γ} {D} {b = b} pure p = compiler-at N (C.declarations Γ) (declaration-work Γ)
  (C.order D) (C.simple D (C.ground-index Γ)) (Surface.encode (Γ L.▻ D) (View.forget b))
  (suc-≤-suc le) (≤-trans (Levels.order-height D) (≤-trans dN (ten N)))
  (simple-levels-at D (C.ground-index Γ) dN) (declaration-fields N Γ ch)
  (encode-levels-at N pure child) (simple-height-at D (C.ground-index Γ) dN)
  (λ i → ≤-trans (H.declarations-height Γ i) (≤-·k ch))
  (λ i → declaration-at N Γ i ch le) (encode-height-at N (Γ L.▻ D) (View.forget b) child)
  where
  child = ≤-trans (budget-lambda Γ D (View.forget b)) p
  ch = input-context Γ (View.lambda D (View.forget b)) p
  le = input-length Γ (View.lambda D (View.forget b)) p
  dN = lambda-domain N Γ D (View.forget b) p

applied-budget : Nat → Nat
applied-budget N = 3 ^ suc N + (3 ^ suc N + (2 · suc N +
  (type-budget (suc N) N N + (family-budget N + code-payload-budget N))))

private
  applied-bound : (N : Nat) (Γ : L.Con) (F : Ty)
    (f x : T.Code (suc (L.length Γ))) → L.length Γ ≤ N → H.type-height F ≤ N
    → Payload.size (Surface.applied Γ F f x) ≤ code-payload-budget N
    → applied-work Γ F f x ≤ applied-budget N
  applied-bound N Γ F f x le hf payload = ≤-+-≤ (node-at N (Surface.domain F) hd)
    (≤-+-≤ (node-at N (Surface.codomain F) he)
      (≤-+-≤ (Bound.product-monotone {a = 2} {b = 2} ≤-refl (suc-≤-suc le))
        (≤-+-≤ (simple-uniform N (Surface.domain F) (C.ground-index Γ) (suc-≤-suc le) hd)
          (≤-+-≤ (family-work-bound N (Surface.domain F) (Surface.codomain F) (C.ground-index Γ) (suc-≤-suc le) hd he) payload))))
    where
    hd = ≤-trans (H.domain-height F) hf
    he = ≤-trans (H.codomain-height F) hf

slot-local lambda-local application-local encode-local : Nat → Nat
slot-local N = 1 + (N + code-payload-budget N)
lambda-local N = 1 + (3 ^ suc N + (suc N + (type-budget (suc N) N N + compiler-work-budget N)))
application-local N = 1 + (apparent-local N · N + applied-budget N)
encode-local N = slot-local N + (lambda-local N + application-local N)

private
  slot-room : (N : Nat) → slot-local N ≤ encode-local N
  slot-room N = ≤SumLeft
  lambda-room : (N : Nat) → lambda-local N ≤ encode-local N
  lambda-room N = ≤-trans {m = lambda-local N + application-local N} (≤SumLeft {k = application-local N}) (≤SumRight {k = slot-local N})
  application-room : (N : Nat) → application-local N ≤ encode-local N
  application-room N = ≤-trans {m = lambda-local N + application-local N} (≤SumRight {k = lambda-local N}) (≤SumRight {k = slot-local N})
  lambda-reorder : (a b c d e : Nat) → 1 + (a + (b + (c + (d + e))))
    ≡ (1 + (a + (b + (c + e)))) + d
  lambda-reorder a b c d e = solveℕ!
  application-reorder : (a b c d : Nat) → 1 + (a + (b + (c + d)))
    ≡ (1 + (a + d)) + (b + c)
  application-reorder a b c d = solveℕ!

encode-work-bound : (N : Nat) {Γ : L.Con} {D : Ty} {t : L.Source Γ D} → C.Pure t
  → input-budget Γ (View.forget t) ≤ N
  → encode-work Γ (View.forget t) ≤ encode-local N · H.weight (View.forget t)
encode-work-bound N {Γ} (C.pure-var i) p = subst (encode-work Γ (View.forget (L.var i)) ≤_)
  (sym (times-one (encode-local N))) (≤-trans (suc-≤-suc (≤-+-≤ index (encode-payload-at N (C.pure-var i) p))) (slot-room N))
  where
  index : St.index (L.eraseVar i) ≤ N
  index = ≤-trans (≤-trans ≤-sucℕ (Ranks.index-bound (L.eraseVar i))) (input-length Γ (View.forget (L.var i)) p)
encode-work-bound N {Γ} (C.pure-lam {D = D} {b = b} pure) p =
  subst (_≤ encode-local N · H.weight (View.forget (L.lam b)))
    (sym (lambda-reorder (order-work D) (suc (L.length Γ)) (simple-work D (C.ground-index Γ))
      (encode-work (Γ L.▻ D) (View.forget b))
      (Compiler.compile-work (C.declarations Γ) (declaration-work Γ) (C.order D)
        (C.simple D (C.ground-index Γ)) (Surface.encode (Γ L.▻ D) (View.forget b)))))
    (≤-trans (subst (local-work + encode-work (Γ L.▻ D) (View.forget b) ≤_)
      (count-step (encode-local N) (H.weight (View.forget b)))
      (≤-+-≤ (≤-trans branch-bound (lambda-room N)) (encode-work-bound N pure child)))
      (Bound.product-monotone {a = encode-local N} {b = encode-local N} ≤-refl (suc-≤-suc ≤SumRight)))
  where
  child = ≤-trans (budget-lambda Γ D (View.forget b)) p
  le = input-length Γ (View.lambda D (View.forget b)) p
  dN = lambda-domain N Γ D (View.forget b) p
  local-work = 1 + (order-work D + (suc (L.length Γ) + (simple-work D (C.ground-index Γ) +
    Compiler.compile-work (C.declarations Γ) (declaration-work Γ) (C.order D)
      (C.simple D (C.ground-index Γ)) (Surface.encode (Γ L.▻ D) (View.forget b)))))
  branch-bound : local-work ≤ lambda-local N
  branch-bound = suc-≤-suc (≤-+-≤ (node-at N D dN) (≤-+-≤ (suc-≤-suc le)
    (≤-+-≤ (simple-uniform N D (C.ground-index Γ) (suc-≤-suc le) dN) (lambda-compiler-bound N pure p))))
encode-work-bound N {Γ} (C.pure-app {f = f} {x = x} pf px) p =
  subst (_≤ encode-local N · H.weight (View.forget (L.app f x)))
    (sym (application-reorder (apparent-work Γ (View.forget f))
      (encode-work Γ (View.forget f)) (encode-work Γ (View.forget x))
      (applied-work Γ (View.apparent Γ (View.forget f)) (Surface.encode Γ (View.forget f)) (Surface.encode Γ (View.forget x)))))
    (subst (local-work + (encode-work Γ (View.forget f) + encode-work Γ (View.forget x)) ≤_)
      (collect (encode-local N) (H.weight (View.forget f)) (H.weight (View.forget x)))
      (≤-+-≤ (≤-trans branch-bound (application-room N))
        (≤-+-≤ (encode-work-bound N pf left) (encode-work-bound N px right))))
  where
  left = ≤-trans (budget-left Γ (View.forget f) (View.forget x)) p
  right = ≤-trans (budget-right Γ (View.forget f) (View.forget x)) p
  local-work = 1 + (apparent-work Γ (View.forget f) + applied-work Γ (View.apparent Γ (View.forget f))
    (Surface.encode Γ (View.forget f)) (Surface.encode Γ (View.forget x)))
  branch-bound : local-work ≤ application-local N
  branch-bound = suc-≤-suc (≤-+-≤
    (≤-trans (apparent-work-bound N Γ (View.forget f) left)
      (Bound.product-monotone {a = apparent-local N} {b = apparent-local N} ≤-refl (input-weight Γ (View.forget f) left)))
    (applied-bound N Γ (View.apparent Γ (View.forget f)) (Surface.encode Γ (View.forget f)) (Surface.encode Γ (View.forget x))
      (input-length Γ (View.forget (L.app f x)) p)
      (≤-trans (H.apparent-height Γ (View.forget f)) (input-sum Γ (View.forget f) left))
      (encode-payload-at N (C.pure-app pf px) p)))
  collect : (v a b : Nat) → v + (v · a + v · b) ≡ v · suc (a + b)
  collect v a b = solveℕ!

-- One elementary expression controls construction of the ENTIRE closed output.
-- The source is traversed and compiled; this bound does not normalize it.
construction-budget : Nat → Nat
construction-budget N = 1 + (encode-local N · N + compiler-work-budget N)

private
  empty-budget : (t : View.View zero) → input-budget L.ε t ≡ H.weight t
  empty-budget t = Cubical.Data.Nat.+-zero (H.weight t)

close-work-bound : (N : Nat) {D : Ty} {t : L.Source L.ε D} → C.Pure t
  → H.weight (View.forget t) ≤ N → close-work (View.forget t) ≤ construction-budget N
close-work-bound N {t = t} pure p = suc-≤-suc (≤-+-≤
  (≤-trans (encode-work-bound N pure input)
    (Bound.product-monotone {a = encode-local N} {b = encode-local N} ≤-refl p))
  (compiler-at N Atoms.empty (λ ()) zero (T.universe zero) (Surface.encode L.ε (View.forget t))
    zero-≤ zero-≤ zero-≤ (λ ()) (encode-levels-at N pure input) zero-≤ (λ ()) (λ ())
    (encode-height-at N L.ε (View.forget t) input)))
  where
  input : input-budget L.ε (View.forget t) ≤ N
  input = subst (_≤ N) (sym (empty-budget (View.forget t))) p

import CombinatoryChurchEncodingSound as Sound
import BoundedReduction as Native

source-construction-cost : {D : Ty} (t : L.Source L.ε D) → C.Pure t
  → Prefix.work (close (View.forget t)) ≤ construction-budget (Native.nodes (Sound.erase t))
source-construction-cost t pure = close-work-bound (Native.nodes (Sound.erase t)) pure (H.weight-nodes t)
