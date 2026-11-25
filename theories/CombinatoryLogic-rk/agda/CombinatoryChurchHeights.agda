{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchHeights where

-- Heights of inferred simple types and actual annotated code. The source
-- weight counts explicit Church annotations, never hidden typing derivations.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BinderFreeCore using (Ty; ι; _⇒_)
open import Cubical.Data.Nat using (_+_; _·_; _^_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (tt)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import SKSource as L
import SKSourceEquality as View
import CatalogueStages as St
import CatalogueBasis as Basis
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryPrefixReannotation as P
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryChurchEncoding as C
import CombinatoryChurchSurface as Surface
import CombinatoryChurchEncodingSound as Sound
import BoundedReduction as Native
import CombinatoryCodeSize as Size
import CombinatoryFullMeasure as Full
import FiniteBounds as Bound
open import CombinatoryCodeHeight as H using
  (height; max-left; max-right; max-least; rename-height; prefix-height; compile-fixed-height; compiler-bound)
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

type-height : Ty → Nat
type-height ι = zero
type-height (D ⇒ E) = suc (max (type-height D) (type-height E))

context-height : L.Con → Nat
context-height L.ε = zero
context-height (Γ L.▻ D) = max (context-height Γ) (type-height D)

weight : View.View n → Nat
weight (View.slot i) = 1
weight (View.literal i) = 1
weight (View.lambda D b) = suc (type-height D + weight b)
weight (View.apply f x) = suc (weight f + weight x)

max-sum : (a b : Nat) → max a b ≤ a + b
max-sum a b = max-least {a = a} {b = b} {c = a + b} (≤SumLeft {n = a} {k = b}) (≤SumRight {n = b} {k = a})

lookup-height : (Γ : L.Con) (i : Fin (L.length Γ))
  → type-height (fst (View.variableAt Γ i)) ≤ context-height Γ
lookup-height L.ε ()
lookup-height (Γ L.▻ D) i = St.fin-cases
  (λ i → type-height (fst (View.variableAt (Γ L.▻ D) i)) ≤ context-height (Γ L.▻ D)) i
  (max-right (context-height Γ) (type-height D))
  (λ j → ≤-trans (lookup-height Γ j) (max-left (context-height Γ) (type-height D)))

apparent-application : (Γ : L.Con) (f x : View.View (L.length Γ))
  → type-height (View.apparent Γ (View.apply f x)) ≤ type-height (View.apparent Γ f)
apparent-application Γ f x with View.apparent Γ f
... | ι = zero-≤
... | D ⇒ E = ≤-suc (max-right (type-height D) (type-height E))

private
  lambda-arithmetic : (a b c : Nat) → suc ((a + b) + c) ≡ a + suc (b + c)
  lambda-arithmetic a b c = solveℕ!
  simple-arithmetic : (a : Nat) → 2 + (3 + a · 5) ≡ suc a · 5
  simple-arithmetic a = solveℕ!

apparent-height : (Γ : L.Con) (t : View.View (L.length Γ))
  → type-height (View.apparent Γ t) ≤ context-height Γ + weight t
apparent-height Γ (View.slot i) = ≤-trans (lookup-height Γ i) ≤SumLeft
apparent-height Γ (View.literal i) = zero-≤
apparent-height Γ (View.lambda D b) = subst (λ h → type-height (View.apparent Γ (View.lambda D b)) ≤ h) arithmetic
  (suc-≤-suc (max-least domain body))
  where
  domain : type-height D ≤ (context-height Γ + type-height D) + weight b
  domain = ≤-trans (≤SumRight {n = type-height D} {k = context-height Γ}) (≤SumLeft {n = context-height Γ + type-height D} {k = weight b})
  body : type-height (View.apparent (Γ L.▻ D) b) ≤ (context-height Γ + type-height D) + weight b
  body = ≤-trans (apparent-height (Γ L.▻ D) b) (≤-+k (max-sum (context-height Γ) (type-height D)))
  arithmetic : suc ((context-height Γ + type-height D) + weight b)
    ≡ context-height Γ + suc (type-height D + weight b)
  arithmetic = lambda-arithmetic (context-height Γ) (type-height D) (weight b)
apparent-height Γ (View.apply f x) = ≤-trans (apparent-application Γ f x)
  (≤-trans (apparent-height Γ f) (≤-k+ (≤-suc ≤SumLeft)))

constant-height : (a b : Nat) (D E : T.Code n) {h : Nat}
  → height D ≤ h → height E ≤ h
  → height (Bracket.constant zero a (T.universe b) D E) ≤ 3 + h
constant-height a b D E p q = prefix-height (P.original (Basis.K zero a))
  (P.snoc (P.snoc (P.snoc P.empty (T.universe b)) D) E) (((tt , zero-≤) , p) , q)

simple-height : (D : Ty) (o : Fin n) → height (C.simple D o) ≤ type-height D · 5
simple-height ι o = zero-≤
simple-height (D ⇒ E) o = subst (λ h → height (C.simple (D ⇒ E) o) ≤ h) arithmetic
  (prefix-height (P.original (Basis.P (C.order D) (C.order E)))
    (P.snoc (P.snoc P.empty (C.simple D o)) (C.family D E o))
    ((tt , ≤-trans domain ≤SumRight) , family))
  where
  h = max (type-height D) (type-height E) · 5
  domain : height (C.simple D o) ≤ h
  domain = ≤-trans (simple-height D o) (≤-·k (max-left (type-height D) (type-height E)))
  codomain : height (C.simple E o) ≤ h
  codomain = ≤-trans (simple-height E o) (≤-·k (max-right (type-height D) (type-height E)))
  family : height (C.family D E o) ≤ 3 + h
  family = constant-height (C.order D) (C.order E) (C.simple D o) (C.simple E o) domain codomain
  arithmetic : 2 + (3 + h) ≡ suc (max (type-height D) (type-height E)) · 5
  arithmetic = simple-arithmetic (max (type-height D) (type-height E))

declarations-height : (Γ : L.Con) (i : Fin (suc (L.length Γ)))
  → height (snd (C.declarations Γ i)) ≤ context-height Γ · 5
declarations-height L.ε i = St.fin-cases
  (λ i → height (snd (C.declarations L.ε i)) ≤ zero) i zero-≤ (λ ())
declarations-height (Γ L.▻ D) i = St.fin-cases
  (λ i → height (snd (C.declarations (Γ L.▻ D) i)) ≤ context-height (Γ L.▻ D) · 5) i
  (subst (λ h → h ≤ context-height (Γ L.▻ D) · 5) (sym (rename-height fsuc (C.simple D (C.ground-index Γ))))
    (≤-trans (simple-height D (C.ground-index Γ))
      (≤-·k (max-right (context-height Γ) (type-height D)))))
  (λ j → subst (λ h → h ≤ context-height (Γ L.▻ D) · 5) (sym (rename-height fsuc (snd (C.declarations Γ j))))
    (≤-trans (declarations-height Γ j)
      (≤-·k (max-left (context-height Γ) (type-height D)))))

domain-height : (D : Ty) → type-height (Surface.domain D) ≤ type-height D
domain-height ι = zero-≤
domain-height (D ⇒ E) = ≤-suc (max-left (type-height D) (type-height E))

codomain-height : (D : Ty) → type-height (Surface.codomain D) ≤ type-height D
codomain-height ι = zero-≤
codomain-height (D ⇒ E) = ≤-suc (max-right (type-height D) (type-height E))

private
  positive : (w : Nat) → 1 ≤ 8 ^ w
  positive zero = ≤-refl
  positive (suc w) = Bound.product-monotone {a = 1} {b = 8} {c = 1} {e = 8 ^ w}
    (7 , refl) (positive w)

  linear-step : (w : Nat) → suc w · 5 + 3 ≤ 8 · (w · 5 + 3)
  linear-step w = w · 35 + 16 , solveℕ!

  linear-power : (w : Nat) → w · 5 + 3 ≤ 8 ^ suc w
  linear-power zero = 5 , refl
  linear-power (suc w) = ≤-trans (linear-step w)
    (Bound.product-monotone {a = 8} {b = 8} ≤-refl (linear-power w))

  commute-three : (w : Nat) → w · 5 + 3 ≡ 3 + w · 5
  commute-three w = solveℕ!

  metadata-power : (w : Nat) → 3 + w · 5 ≤ 8 ^ suc w
  metadata-power w = subst (λ h → h ≤ 8 ^ suc w) (commute-three w) (linear-power w)

  six-eight : (p : Nat) → p · 5 + p ≤ 8 · p
  six-eight p = 2 · p , solveℕ!

  two-eight : (p : Nat) → p + p ≤ 8 · p
  two-eight p = 6 · p , solveℕ!

  successor-sum : (p : Nat) → p + 1 ≡ suc p
  successor-sum p = solveℕ!

  successor-eight : (p : Nat) → 1 ≤ p → suc p ≤ 8 · p
  successor-eight p hp = subst (λ h → h ≤ 8 · p) (successor-sum p)
    (≤-trans (≤-+-≤ (≤-refl {m = p}) hp) (two-eight p))

  compiler-geometric : (w h k : Nat) → h ≤ 8 ^ suc w → k ≤ w · 5
    → compiler-bound k h ≤ 8 ^ suc (suc w)
  compiler-geometric w h k ph pk = ≤-trans
    (≤-+-≤ (≤-·k ph) (≤-trans (≤-k+ pk) (metadata-power w)))
    (six-eight (8 ^ suc w))

-- One fixed exponential bounds the actual output height, including every
-- metadata child and structurally synthesized application domain/codomain.
encode-height : (Γ : L.Con) (t : View.View (L.length Γ))
  → height (Surface.encode Γ t) ≤ 8 ^ suc (context-height Γ + weight t)
encode-height Γ (View.slot i) = zero-≤
encode-height Γ (View.literal i) = zero-≤
encode-height Γ (View.lambda D b) =
  subst (λ h → height (Surface.encode Γ (View.lambda D b)) ≤ 8 ^ suc h)
    (lambda-arithmetic (context-height Γ) (type-height D) (weight b))
    (≤-trans (compile-fixed-height (C.declarations Γ) (C.order D)
      (C.simple D (C.ground-index Γ)) (Surface.encode (Γ L.▻ D) b) domain declarations)
      (compiler-geometric w (height (Surface.encode (Γ L.▻ D) b)) h body environment))
  where
  w = (context-height Γ + type-height D) + weight b
  h = max (context-height Γ) (type-height D) · 5
  domain : height (C.simple D (C.ground-index Γ)) ≤ h
  domain = ≤-trans (simple-height D (C.ground-index Γ))
    (≤-·k (max-right (context-height Γ) (type-height D)))
  declarations : ∀ i → height (snd (C.declarations Γ i)) ≤ h
  declarations i = ≤-trans (declarations-height Γ i)
    (≤-·k (max-left (context-height Γ) (type-height D)))
  body : height (Surface.encode (Γ L.▻ D) b) ≤ 8 ^ suc w
  body = ≤-trans (encode-height (Γ L.▻ D) b)
    (Bound.power-exponent-monotone 8 (7 , refl)
      (suc-≤-suc (≤-+k (max-sum (context-height Γ) (type-height D)))))
  environment : h ≤ w · 5
  environment = ≤-·k (≤-trans (max-sum (context-height Γ) (type-height D)) ≤SumLeft)
encode-height Γ (View.apply f x) =
  subst (λ h → height (Surface.encode Γ (View.apply f x)) ≤ 8 ^ suc h)
    (lambda-arithmetic (context-height Γ) (weight f) (weight x))
    (≤-trans (suc-≤-suc (max-least domain (max-least family (max-least function argument))))
      (successor-eight p (positive (suc w))))
  where
  w = (context-height Γ + weight f) + weight x
  p = 8 ^ suc w
  F = View.apparent Γ f
  apparent : type-height F ≤ w
  apparent = ≤-trans (apparent-height Γ f) ≤SumLeft
  d : height (C.simple (Surface.domain F) (C.ground-index Γ)) ≤ w · 5
  d = ≤-trans (simple-height (Surface.domain F) (C.ground-index Γ))
    (≤-·k (≤-trans (domain-height F) apparent))
  e : height (C.simple (Surface.codomain F) (C.ground-index Γ)) ≤ w · 5
  e = ≤-trans (simple-height (Surface.codomain F) (C.ground-index Γ))
    (≤-·k (≤-trans (codomain-height F) apparent))
  domain : height (C.simple (Surface.domain F) (C.ground-index Γ)) ≤ p
  domain = ≤-trans d (≤-trans ≤SumRight (metadata-power w))
  family : height (C.family (Surface.domain F) (Surface.codomain F) (C.ground-index Γ)) ≤ p
  family = ≤-trans (constant-height (C.order (Surface.domain F)) (C.order (Surface.codomain F))
    (C.simple (Surface.domain F) (C.ground-index Γ))
    (C.simple (Surface.codomain F) (C.ground-index Γ)) d e) (metadata-power w)
  function : height (Surface.encode Γ f) ≤ p
  function = ≤-trans (encode-height Γ f)
    (Bound.power-exponent-monotone 8 {m = suc (context-height Γ + weight f)} {n = suc w}
      (7 , refl) (suc-≤-suc (≤SumLeft {n = context-height Γ + weight f} {k = weight x})))
  argument : height (Surface.encode Γ x) ≤ p
  argument = ≤-trans (encode-height Γ x)
    (Bound.power-exponent-monotone 8 {m = suc (context-height Γ + weight x)} {n = suc w}
      (7 , refl) (suc-≤-suc (≤-+k {k = weight x} (≤SumLeft {n = context-height Γ} {k = weight f}))))

close-height : (t : View.View zero)
  → height (Surface.close t) ≤ compiler-bound zero (8 ^ suc (weight t))
close-height t = ≤-trans
  (compile-fixed-height Atoms.empty zero (T.universe zero) (Surface.encode L.ε t) zero-≤ (λ ()))
  (≤-+k (≤-·k (encode-height L.ε t)))

close-size : (t : View.View zero)
  → Full.size (Surface.close t) ≤ 5 ^ suc (compiler-bound zero (8 ^ suc (weight t)))
close-size t = ≤-trans (Size.size-height (Surface.close t))
  (Bound.power-exponent-monotone 5 (4 , refl) (suc-≤-suc (close-height t)))

-- The exponent's input weight is bounded by the original Church syntax
-- node count, with all lambda annotations retained. Unary index/literal
-- serialization can only increase this input measure.
type-height-nodes : (D : Ty) (o : Fin n) → type-height D ≤ Native.nodes (Sound.code D o)
type-height-nodes ι o = zero-≤
type-height-nodes (D ⇒ E) o = suc-≤-suc
  (max-least (≤-trans (type-height-nodes D o) ≤SumLeft)
    (≤-trans (type-height-nodes E (fsuc o)) ≤SumRight))

weight-nodes : ∀ {Γ D} (t : L.Source Γ D)
  → weight (View.forget t) ≤ Native.nodes (Sound.erase t)
weight-nodes (L.var i) = ≤-refl
weight-nodes (L.ground i) = ≤-refl
weight-nodes {Γ} (L.lam {A = D} b) = suc-≤-suc
  (≤-+-≤ (type-height-nodes D (C.ground-index Γ)) (weight-nodes b))
weight-nodes (L.app f x) = suc-≤-suc (≤-+-≤ (weight-nodes f) (weight-nodes x))

source-size : ∀ {D} (t : L.Source L.ε D)
  → Full.size (Surface.close (View.forget t))
    ≤ 5 ^ suc (compiler-bound zero (8 ^ suc (Native.nodes (Sound.erase t))))
source-size t = ≤-trans (close-size (View.forget t))
  (Bound.power-exponent-monotone 5 (4 , refl) (suc-≤-suc
    (≤-+k (≤-·k (Bound.power-exponent-monotone 8 (7 , refl)
      (suc-≤-suc (weight-nodes t)))))))
