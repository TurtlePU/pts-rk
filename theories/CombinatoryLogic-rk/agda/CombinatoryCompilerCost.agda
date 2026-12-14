{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCompilerCost where

-- Instrumented fixed-classifier bracket compiler. The context callback's
-- work is explicit: constructing/reindexing declarations is not free.
-- The counters are ghost accounting, as in the normalization cost model.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat using (_+_; _·_; _^_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryPrefixReannotation as P
import CombinatoryPrefixCost as Cost
import CombinatoryAnnotatedBracket as C
import CombinatoryCodePayload as Payload
import CombinatoryCodeLevels as L
import CombinatoryCodeHeight as H
import CombinatoryFullMeasure as Full
import FiniteBounds as Bound
open Cost using (Costed; measured; value; work)
private module T = A.Syntax A.CatalogueAtom
private variable n r h w : Nat

spend : {X : Set} → Nat → Costed X → Costed X
spend c t = measured (value t) (c + work t)

constant : (a b : Nat) → T.Code n → T.Code n → T.Code n → Costed (T.Code n)
constant a b D E t = Cost.annotated (P.original (B.K a b))
  (P.snoc (P.snoc (P.snoc P.empty D) E) t)
identity : (a : Nat) → T.Code n → Costed (T.Code n)
identity a D = Cost.annotated (P.original (B.I1 a)) (P.snoc P.empty D)
-- The ghost recurrence follows exactly the existing compiler's four child
-- calls. Its output is the existing data function; no second compiler or
-- runtime evaluation of the counter is part of the operation-cost claim.
compile-work : (Γ : C.Context n) → (Fin n → Nat) → Nat → T.Code n → T.Code (suc n) → Nat
compile-work Γ lookup a D (T.universe i) = 1 + work (constant zero a (T.universe zero) D (T.universe i))
compile-work Γ lookup a D (T.atom q) = suc (Payload.size (A.classifier-program q)) +
  work (constant (A.catalogue-rank q) a (T.rename (λ ()) (A.classifier-program q)) D (T.atom q))
compile-work Γ lookup a D (T.var i) = St.fin-cases (λ _ → Nat) i
  (1 + work (identity a D))
  (λ j → suc (lookup j) + work (constant (fst (Γ j)) a (snd (Γ j)) D (T.var j)))
compile-work Γ lookup a D (T.application b c E F f x) = 1 +
  ((compile-work Γ lookup a D E + (compile-work Γ lookup a D F +
    (compile-work Γ lookup a D f + compile-work Γ lookup a D x))) +
  work (Cost.annotated (P.original (B.S a b c))
    (P.snoc (P.snoc (P.snoc (P.snoc (P.snoc P.empty D)
      (C.compile-fixed Γ a D E)) (C.compile-fixed Γ a D F))
      (C.compile-fixed Γ a D f)) (C.compile-fixed Γ a D x))))

compile : (Γ : C.Context n) → (Fin n → Nat) → Nat → T.Code n → T.Code (suc n) → Costed (T.Code n)
compile Γ lookup a D t = measured (C.compile-fixed Γ a D t) (compile-work Γ lookup a D t)
compile-agrees : (Γ : C.Context n) (lookup : Fin n → Nat) (a : Nat) (D : T.Code n) (t : T.Code (suc n))
  → value (compile Γ lookup a D t) ≡ C.compile-fixed Γ a D t
compile-agrees Γ lookup a D t = refl

-- The prefix arity is at most five at these call sites. Each input node
-- invokes precisely one such prefix, plus its explicit callback charge.
abstract
  prefix-rate : Nat → Nat → Nat → Nat
  prefix-rate n r h = suc (Payload.node-bound (10 + r) n) + Cost.budget n (10 + r) h 5
  prefix-rate-formula : (n r h : Nat) → prefix-rate n r h
    ≡ suc (Payload.node-bound (10 + r) n) +
      (6 + Payload.node-bound (10 + r) n · 5 ^ (6 + h)) · 4 ^ 6
  prefix-rate-formula n r h = refl
  prefix-bound : {k : Nat} (q : P.Head) (xs : P.Arguments n)
    → L.HeadBound k q → P.length xs · 2 + k ≤ 10 + r
    → L.ArgumentsBound (10 + r) xs → H.ArgumentsBound xs h → P.length xs ≤ 5
    → work (Cost.annotated q xs) ≤ prefix-rate n r h
  prefix-bound {n = n} {r = r} {h = h} {k = k} q xs pq room ls hs len =
    ≤-trans {k = work (Cost.annotated q xs)}
      {m = suc (Payload.node-bound (10 + r) n) + Cost.budget n (10 + r) h (P.length xs)}
      {n = prefix-rate n r h}
      (Cost.annotated-work-bound {n = n} {r = k} {s = 10 + r} {h = h} q xs pq room ls hs)
      (≤-k+ {m = Cost.budget n (10 + r) h (P.length xs)} {n = Cost.budget n (10 + r) h 5}
        {k = suc (Payload.node-bound (10 + r) n)}
        (Cost.budget-monotone n (10 + r) {h = h} {h′ = h} {l = P.length xs} {l′ = 5} ≤-refl len))

rate : Nat → Nat → Nat → Nat → Nat
rate n r h w = suc (w + Payload.node-bound (10 + r) zero) + prefix-rate n r h

private
  one : (v : Nat) → v · 1 ≡ v
  one v = solveℕ!
  sum-rate : (v d e f x : Nat) → v + (v · d + (v · e + (v · f + v · x)))
    ≡ v · suc (d + (e + (f + x)))
  sum-rate v d e f x = solveℕ!
  reorder : (c d e f x p : Nat) → c + ((d + (e + (f + x))) + p)
    ≡ (c + p) + (d + (e + (f + x)))
  reorder c d e f x p = solveℕ!
  bound-monotone : {H a b : Nat} → a ≤ b → H.compiler-bound H a ≤ H.compiler-bound H b
  bound-monotone p = ≤-+k (≤-·k p)
  contains-domain : (H d : Nat) → H ≤ H.compiler-bound H d
  contains-domain H d = ≤-trans (≤SumRight {k = 3}) ≤SumRight

private
  classifier-nodes : (q : A.CatalogueAtom) → Full.size (A.classifier-program q) ≡ 1
  classifier-nodes (A.base (A.K a b)) = refl
  classifier-nodes (A.base (A.P a b)) = refl
  classifier-nodes (A.base (A.S a b c)) = refl
  classifier-nodes (A.classifier k) = refl
  classifier-nodes (A.stage k) = refl
  classifier-nodes (A.I1 a) = refl
  classifier-nodes (A.I6 a b) = refl
  classifier-nodes (A.I7 a b) = refl
  classifier-nodes (A.P3 a b c) = refl

compile-work-bound : {n r h w H : Nat} (Γ : C.Context n) (lookup : Fin n → Nat)
  (a : Nat) (D : T.Code n) (t : T.Code (suc n))
  → a ≤ r → L.Levels r D → (∀ i → (fst (Γ i) ≤ r) × L.Levels r (snd (Γ i))) → L.Levels r t
  → H.height D ≤ H → (∀ i → H.height (snd (Γ i)) ≤ H)
  → (∀ i → lookup i ≤ w) → H.compiler-bound H (H.height t) ≤ h
  → work (compile Γ lookup a D t) ≤ rate n r h w · Full.size t
compile-work-bound {n = n} {r = r} {h = h} {w = w} {H} Γ lookup a D (T.universe i)
  pa pD pΓ pi hD hΓ lw out = subst (λ v → compile-work Γ lookup a D (T.universe i) ≤ v) (sym (one (rate n r h w)))
    (≤-+-≤ (suc-≤-suc {m = zero} {n = w + Payload.node-bound (10 + r) zero} zero-≤)
      (prefix-bound (P.original (B.K zero a))
        (P.snoc (P.snoc (P.snoc P.empty (T.universe zero)) D) (T.universe i))
        (zero-≤ , pa) (4 , refl)
        (((tt , zero-≤) , L.levels-monotone D (10 , refl) pD) , ≤-trans pi (10 , refl))
        (((tt , zero-≤) , ≤-trans hD (≤-trans (contains-domain H zero) out)) , zero-≤) (2 , refl)))
compile-work-bound {n = n} {r = r} {h = h} {w = w} {H} Γ lookup a D (T.atom q)
  pa pD pΓ pq hD hΓ lw out = subst (λ v → compile-work Γ lookup a D (T.atom q) ≤ v) (sym (one (rate n r h w)))
    (≤-+-≤ (suc-≤-suc (≤-trans cls-size ≤SumRight))
      (prefix-bound (P.original (B.K (A.catalogue-rank q) a))
        (P.snoc (P.snoc (P.snoc P.empty (T.rename (λ ()) (A.classifier-program q))) D) (T.atom q))
        (L.catalogue-rank q pq , ≤-trans pa (2 , refl)) (2 , refl)
        (((tt , L.rename-levels (λ ()) (A.classifier-program q)
          (L.levels-monotone (A.classifier-program q) (8 , refl) (L.classifier-levels q pq)))
          , L.levels-monotone D (10 , refl) pD) , L.atom-monotone q (10 , refl) pq)
        (((tt , subst (_≤ h) (sym (H.rename-height (λ ()) (A.classifier-program q)
          ∙ H.classifier-height q)) zero-≤)
          , ≤-trans hD (≤-trans (contains-domain H zero) out)) , zero-≤) (2 , refl)))
  where
  cls-size : Payload.size (A.classifier-program q) ≤ Payload.node-bound (10 + r) zero
  cls-size = subst (Payload.size (A.classifier-program q) ≤_)
    (cong (Payload.node-bound (10 + r) zero ·_) (classifier-nodes q) ∙ one (Payload.node-bound (10 + r) zero))
    (Payload.size-bound (A.classifier-program q)
      (L.levels-monotone (A.classifier-program q) (8 , refl) (L.classifier-levels q pq)))
compile-work-bound {n = n} {r = r} {h = h} {w = w} {H} Γ lookup a D (T.var i)
  pa pD pΓ pi hD hΓ lw out = St.fin-cases
    (λ j → work (compile Γ lookup a D (T.var j)) ≤ rate n r h w · 1) i
    (subst (λ v → compile-work Γ lookup a D (T.var fzero) ≤ v) (sym (one (rate n r h w)))
    (≤-+-≤ (suc-≤-suc {m = zero} {n = w + Payload.node-bound (10 + r) zero} zero-≤)
      (prefix-bound (P.original (B.I1 a)) (P.snoc P.empty D) pa (8 , refl)
        (tt , L.levels-monotone D (10 , refl) pD)
        (tt , ≤-trans hD (≤-trans (contains-domain H zero) out)) (4 , refl))))
    (λ i → subst (λ v → compile-work Γ lookup a D (T.var (fsuc i)) ≤ v) (sym (one (rate n r h w)))
    (≤-+-≤ (suc-≤-suc (≤-trans (lw i) ≤SumLeft))
      (prefix-bound (P.original (B.K (fst (Γ i)) a))
        (P.snoc (P.snoc (P.snoc P.empty (snd (Γ i))) D) (T.var i))
        (fst (pΓ i) , pa) (4 , refl)
        (((tt , L.levels-monotone (snd (Γ i)) (10 , refl) (snd (pΓ i)))
          , L.levels-monotone D (10 , refl) pD) , tt)
        (((tt , ≤-trans (hΓ i) room) , ≤-trans hD room) , zero-≤) (2 , refl))))
  where room = ≤-trans (contains-domain H zero) out
compile-work-bound {n = n} {r = r} {h = h} {w = w} {H} Γ lookup a D (T.application b c E F f x)
  pa pD pΓ (pb , pc , pE , pF , pf , px) hD hΓ lw out =
  subst (_≤ rate n r h w · Full.size (T.application b c E F f x))
    (sym (reorder 1 (compile-work Γ lookup a D E) (compile-work Γ lookup a D F)
      (compile-work Γ lookup a D f) (compile-work Γ lookup a D x) _))
    (subst (λ v → (1 + work (Cost.annotated (P.original (B.S a b c)) args)) + (compile-work Γ lookup a D E + (compile-work Γ lookup a D F + (compile-work Γ lookup a D f + compile-work Γ lookup a D x))) ≤ v) (sum-rate (rate n r h w) (Full.size E) (Full.size F) (Full.size f) (Full.size x))
      (≤-+-≤ (≤-+-≤ (suc-≤-suc {m = zero} {n = w + Payload.node-bound (10 + r) zero} zero-≤)
        (prefix-bound (P.original (B.S a b c)) args (pa , pb , pc) ≤-refl levels heights ≤-refl))
        (≤-+-≤ (recur E pE e≤) (≤-+-≤ (recur F pF f≤) (≤-+-≤ (recur f pf fun≤) (recur x px x≤))))))
  where
  args = P.snoc (P.snoc (P.snoc (P.snoc (P.snoc P.empty D)
    (C.compile-fixed Γ a D E)) (C.compile-fixed Γ a D F))
    (C.compile-fixed Γ a D f)) (C.compile-fixed Γ a D x)
  m₂ = max (H.height f) (H.height x)
  m₃ = max (H.height F) m₂
  m = max (H.height E) m₃
  e≤ : H.height E ≤ suc m
  e≤ = ≤-trans (H.max-left (H.height E) m₃) ≤-sucℕ
  f≤ : H.height F ≤ suc m
  f≤ = ≤-trans (H.max-left (H.height F) m₂) (≤-trans (H.max-right (H.height E) m₃) ≤-sucℕ)
  fun≤ : H.height f ≤ suc m
  fun≤ = ≤-trans (H.max-left (H.height f) (H.height x))
    (≤-trans (H.max-right (H.height F) m₂) (≤-trans (H.max-right (H.height E) m₃) ≤-sucℕ))
  x≤ : H.height x ≤ suc m
  x≤ = ≤-trans (H.max-right (H.height f) (H.height x))
    (≤-trans (H.max-right (H.height F) m₂) (≤-trans (H.max-right (H.height E) m₃) ≤-sucℕ))
  smaller : (t : T.Code (suc n)) → H.height t ≤ suc m → H.compiler-bound H (H.height t) ≤ h
  smaller t ht = ≤-trans (bound-monotone ht) out
  ht : (t : T.Code (suc n)) → H.height t ≤ suc m → H.height (C.compile-fixed Γ a D t) ≤ h
  ht t p = ≤-trans (H.compile-fixed-height Γ a D t hD hΓ) (smaller t p)
  levels : L.ArgumentsBound (10 + r) args
  levels = (((((tt , L.levels-monotone D (10 , refl) pD)
    , L.compile-fixed-levels Γ a D E pa pD pΓ pE)
    , L.compile-fixed-levels Γ a D F pa pD pΓ pF)
    , L.compile-fixed-levels Γ a D f pa pD pΓ pf)
    , L.compile-fixed-levels Γ a D x pa pD pΓ px)
  heights : H.ArgumentsBound args h
  heights = (((((tt , ≤-trans hD (≤-trans (contains-domain H (suc m)) out))
    , ht E e≤) , ht F f≤) , ht f fun≤) , ht x x≤)
  recur : (t : T.Code (suc n)) → L.Levels r t → H.height t ≤ suc m
    → compile-work Γ lookup a D t ≤ rate n r h w · Full.size t
  recur t p ht′ = compile-work-bound Γ lookup a D t pa pD pΓ p hD hΓ lw (smaller t ht′)

-- Direct elementary bound, with no supplied output-height or work premise.
compile-bound : {n r H w : Nat} (Γ : C.Context n) (lookup : Fin n → Nat)
  (a : Nat) (D : T.Code n) (t : T.Code (suc n))
  → a ≤ r → L.Levels r D → (∀ i → (fst (Γ i) ≤ r) × L.Levels r (snd (Γ i))) → L.Levels r t
  → H.height D ≤ H → (∀ i → H.height (snd (Γ i)) ≤ H) → (∀ i → lookup i ≤ w)
  → compile-work Γ lookup a D t ≤ rate n r (H.compiler-bound H (H.height t)) w · Full.size t
compile-bound Γ lookup a D t pa pD pΓ pt hD hΓ lw =
  compile-work-bound Γ lookup a D t pa pD pΓ pt hD hΓ lw ≤-refl
