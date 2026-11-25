{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchLevels where

-- Every numerical universe/rank payload of the actual Church encoding is
-- linearly bounded. The proof-side Pure predicate excludes arbitrary
-- optional ground literals; the encoder itself never consumes that proof.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BinderFreeCore using (Ty; ι; _⇒_)
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import SKSource as L
import SKSourceEquality as View
import CatalogueStages as St
import CatalogueBasis as Basis
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryPrefixReannotation as P
import CombinatoryChurchEncoding as C
import CombinatoryChurchSurface as Surface
import CombinatoryChurchEncodingSound as Sound
import BoundedReduction as Native
open import CombinatoryChurchHeights using
  (type-height; context-height; weight; max-sum; apparent-height; domain-height; codomain-height; weight-nodes)
open import CombinatoryCodeHeight using (max-left; max-right; max-least)
open import CombinatoryCodeLevels using
  (Levels; prefix-levels; levels-monotone; rename-levels; compile-fixed-levels)
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

private
  ten : (r : Nat) → r ≤ r · 10
  ten r = r · 9 , solveℕ!
  room-four : (r : Nat) → 4 + r ≤ suc r · 10
  room-four r = r · 9 + 6 , solveℕ!
  lambda-bound : (a b c : Nat) → 10 + ((a + b) + c) · 10 ≡ (a + suc (b + c)) · 10
  lambda-bound a b c = solveℕ!
  application-bound : (a b c : Nat) → suc ((a + b) + c) · 10 ≡ (a + suc (b + c)) · 10
  application-bound a b c = solveℕ!
  close-bound : (a : Nat) → 10 + a · 10 ≡ suc a · 10
  close-bound a = solveℕ!

order-height : (D : Ty) → C.order D ≤ type-height D
order-height ι = zero-≤
order-height (D ⇒ E) = max-least
  (suc-≤-suc (≤-trans (order-height D) (max-left (type-height D) (type-height E))))
  (≤-suc (≤-trans (order-height E) (max-right (type-height D) (type-height E))))

mutual
  simple-levels : (D : Ty) (o : Fin n) → Levels (type-height D · 10) (C.simple D o)
  simple-levels ι o = tt
  simple-levels (D ⇒ E) o = prefix-levels
    (P.original (Basis.P (C.order D) (C.order E)))
    (P.snoc (P.snoc P.empty (C.simple D o)) (C.family D E o))
    (≤-trans (order-height D) d , ≤-trans (order-height E) e) (room-four m)
    ((tt , levels-monotone (C.simple D o) (≤-·k (≤-suc d)) (simple-levels D o))
      , levels-monotone (C.family D E o) (4 , refl) (family-levels D E o d e))
    where
    m = max (type-height D) (type-height E)
    d = max-left (type-height D) (type-height E)
    e = max-right (type-height D) (type-height E)

  family-levels : (D E : Ty) (o : Fin n) {r : Nat}
    → type-height D ≤ r → type-height E ≤ r → Levels (6 + r · 10) (C.family D E o)
  family-levels D E o {r} d e = prefix-levels (P.original (Basis.K zero (C.order D)))
    (P.snoc (P.snoc (P.snoc P.empty (T.universe (C.order E))) (C.simple D o)) (C.simple E o))
    (zero-≤ , ≤-trans (order-height D) d) (≤-k+ (ten r))
    (((tt , ≤-trans (order-height E) (≤-trans e (≤-trans (ten r) ≤SumRight)))
      , levels-monotone (C.simple D o) (≤-trans (≤-·k d) ≤SumRight) (simple-levels D o))
      , levels-monotone (C.simple E o) (≤-trans (≤-·k e) ≤SumRight) (simple-levels E o))

declarations-levels : (Γ : L.Con) (i : Fin (suc (L.length Γ)))
  → (fst (C.declarations Γ i) ≤ context-height Γ · 10)
    × Levels (context-height Γ · 10) (snd (C.declarations Γ i))
declarations-levels L.ε i = St.fin-cases
  (λ i → (fst (C.declarations L.ε i) ≤ zero) × Levels zero (snd (C.declarations L.ε i)))
  i (zero-≤ , zero-≤) (λ ())
declarations-levels (Γ L.▻ D) i = St.fin-cases
  (λ i → (fst (C.declarations (Γ L.▻ D) i) ≤ context-height (Γ L.▻ D) · 10)
    × Levels (context-height (Γ L.▻ D) · 10) (snd (C.declarations (Γ L.▻ D) i))) i
  (≤-trans (order-height D) (≤-trans (max-right (context-height Γ) (type-height D)) (ten _))
    , rename-levels fsuc (C.simple D (C.ground-index Γ))
      (levels-monotone (C.simple D (C.ground-index Γ))
        (≤-·k (max-right (context-height Γ) (type-height D))) (simple-levels D (C.ground-index Γ))))
  (λ j → ≤-trans (fst (declarations-levels Γ j)) bound
    , rename-levels fsuc (snd (C.declarations Γ j))
      (levels-monotone (snd (C.declarations Γ j)) bound (snd (declarations-levels Γ j))))
  where
  bound = ≤-·k {k = 10} (max-left (context-height Γ) (type-height D))

source-type-height : ∀ {Γ D} (t : L.Source Γ D)
  → type-height D ≤ context-height Γ + weight (View.forget t)
source-type-height {Γ} {D} t = subst (λ h → h ≤ context-height Γ + weight (View.forget t))
  (cong type-height (View.check-type Γ (View.forget t) D (View.forget-check t)))
  (apparent-height Γ (View.forget t))

encode-levels : ∀ {Γ D} {t : L.Source Γ D} → C.Pure t
  → Levels ((context-height Γ + weight (View.forget t)) · 10) (C.encode t)
encode-levels (C.pure-var i) = tt
encode-levels {Γ} (C.pure-lam {D = D} {b = b} pb) =
  subst (λ r → Levels r (C.encode (L.lam b)))
    (lambda-bound (context-height Γ) (type-height D) (weight (View.forget b)))
    (compile-fixed-levels (C.declarations Γ) (C.order D) (C.simple D (C.ground-index Γ)) (C.encode b)
      (≤-trans (order-height D) (≤-trans domain-bound (ten w)))
      (levels-monotone (C.simple D (C.ground-index Γ)) (≤-·k domain-bound)
        (simple-levels D (C.ground-index Γ)))
      declarations body)
  where
  w = (context-height Γ + type-height D) + weight (View.forget b)
  domain-bound : type-height D ≤ w
  domain-bound = ≤-trans (≤SumRight {k = context-height Γ}) ≤SumLeft
  context-bound : context-height Γ ≤ w
  context-bound = ≤-trans (≤SumLeft {k = type-height D}) ≤SumLeft
  declarations : ∀ i → (fst (C.declarations Γ i) ≤ w · 10)
    × Levels (w · 10) (snd (C.declarations Γ i))
  declarations i = ≤-trans (fst (declarations-levels Γ i)) (≤-·k context-bound)
    , levels-monotone (snd (C.declarations Γ i)) (≤-·k context-bound) (snd (declarations-levels Γ i))
  body : Levels (w · 10) (C.encode b)
  body = levels-monotone (C.encode b)
    (≤-·k (≤-+k (max-sum (context-height Γ) (type-height D)))) (encode-levels pb)
encode-levels {Γ} (C.pure-app {D = D} {E = E} {f = f} {x = x} pf px) =
  subst (λ r → Levels r (C.encode (L.app f x)))
    (application-bound (context-height Γ) (weight (View.forget f)) (weight (View.forget x)))
    (rank D d , rank E e
      , levels-monotone (C.simple D o) (≤-·k (≤-suc d)) (simple-levels D o)
      , levels-monotone (C.family D E o) (4 , refl) (family-levels D E o d e)
      , levels-monotone (C.encode f) (≤-·k (≤-suc (≤SumLeft {n = context-height Γ + weight (View.forget f)})))
          (encode-levels pf)
      , levels-monotone (C.encode x) (≤-·k (≤-suc (≤-+k {k = weight (View.forget x)}
          (≤SumLeft {n = context-height Γ} {k = weight (View.forget f)})))) (encode-levels px))
  where
  o = C.ground-index Γ
  w = (context-height Γ + weight (View.forget f)) + weight (View.forget x)
  ftype : type-height (D ⇒ E) ≤ w
  ftype = ≤-trans (source-type-height f) ≤SumLeft
  d : type-height D ≤ w
  d = ≤-trans (domain-height (D ⇒ E)) ftype
  e : type-height E ≤ w
  e = ≤-trans (codomain-height (D ⇒ E)) ftype
  rank : (F : Ty) → type-height F ≤ w → C.order F ≤ suc w · 10
  rank F p = ≤-trans (order-height F) (≤-trans (≤-suc p) (ten (suc w)))

close-levels : ∀ {D} {t : L.Source L.ε D} → C.Pure t
  → Levels (suc (weight (View.forget t)) · 10) (C.close t)
close-levels {t = t} p = subst (λ r → Levels r (C.close t)) (close-bound (weight (View.forget t)))
  (compile-fixed-levels Atoms.empty zero (T.universe zero) (C.encode t) zero-≤ zero-≤ (λ ()) (encode-levels p))

surface-levels : ∀ {D} {t : L.Source L.ε D} → C.Pure t
  → Levels (suc (Native.nodes (Sound.erase t)) · 10) (Surface.close (View.forget t))
surface-levels {t = t} p = subst (Levels (suc (Native.nodes (Sound.erase t)) · 10))
  (sym (Surface.close-agrees t))
  (levels-monotone (C.close t) (≤-·k (suc-≤-suc (weight-nodes t))) (close-levels p))
