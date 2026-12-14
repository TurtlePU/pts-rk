{-# OPTIONS --cubical --safe --guardedness #-}
module RawNormalizationCost where

-- Constructor/word-operation accounting for the existing annotated raw
-- evaluator. Callback costs, binder lifting, and shifts of substitution
-- images are charged explicitly, following NormalizationComplexity/Runtime.v.
-- Counters are ghost accounting; value projections use the existing functions.
open import PTSPrelude
open import Cubical.Data.Sigma.Base using (_×_)
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat using (_+_; _·_; _^_)
open import Cubical.Data.Nat.Order
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CatalogueStages as St
import BoundedReduction as R
import RawSizeBounds as Size
import FiniteBounds as Bound
private variable Label : Set
private variable m n : Nat

lift-rename-work : (Fin m → Nat) → Fin (suc m) → Nat
lift-rename-work cost i = St.fin-cases (λ _ → Nat) i 1 (λ j → suc (cost j))
rename-work : (Fin m → Nat) → R.Raw Label m → Nat
rename-work cost (R.U i) = 1
rename-work cost (R.var i) = suc (cost i)
rename-work cost (R.pi A B) = suc (rename-work cost A + rename-work (lift-rename-work cost) B)
rename-work cost (R.lam A b) = suc (rename-work cost A + rename-work (lift-rename-work cost) b)
rename-work cost (R.app f x) = suc (rename-work cost f + rename-work cost x)

rename-costed : (ρ : Fin m → Fin n) (cost : Fin m → Nat) (t : R.Raw Label m) → R.Raw Label n × Nat
rename-costed ρ cost t = R.rename ρ t , rename-work cost t
rename-agrees : (ρ : Fin m → Fin n) (cost : Fin m → Nat) (t : R.Raw Label m)
  → fst (rename-costed ρ cost t) ≡ R.rename ρ t
rename-agrees ρ cost t = refl

private
  join : (a b k x y : Nat) → 1 ≤ k → x ≤ a · k → y ≤ b · k → suc (x + y) ≤ suc (a + b) · k
  join a b k x y pk px py = subst (suc (x + y) ≤_) equation (≤-+-≤ pk (≤-+-≤ px py))
    where equation : k + (a · k + b · k) ≡ suc (a + b) · k
          equation = solveℕ!

  rename-join : (C a b x y : Nat) → x ≤ a · (suc C + a) → y ≤ b · (suc C + b)
    → suc (x + y) ≤ suc (a + b) · (C + suc (a + b))
  rename-join C a b x y px py = join a b (C + suc (a + b)) x y one
    (≤-trans px (Bound.product-monotone {a = a} {b = a} ≤-refl room-a))
    (≤-trans py (Bound.product-monotone {a = b} {b = b} ≤-refl room-b))
    where
    one : 1 ≤ C + suc (a + b)
    one = C + a + b , solveℕ!
    room-a : suc C + a ≤ C + suc (a + b)
    room-a = b , solveℕ!
    room-b : suc C + b ≤ C + suc (a + b)
    room-b = a , solveℕ!

  raise : {C : Nat} (cost : Fin m → Nat) → (∀ i → cost i ≤ C) → ∀ i → cost i ≤ suc C
  raise cost bound i = ≤-trans (bound i) ≤-sucℕ
  lifted-rename : {C : Nat} (cost : Fin m → Nat) → (∀ i → cost i ≤ C)
    → ∀ i → lift-rename-work cost i ≤ suc C
  lifted-rename {C = C} cost bound i = St.fin-cases
    (λ i → lift-rename-work cost i ≤ suc C) i (suc-≤-suc zero-≤) (λ j → suc-≤-suc (bound j))

rename-bound : (cost : Fin m → Nat) (t : R.Raw Label m) (C : Nat)
  → (∀ i → cost i ≤ C) → rename-work cost t ≤ R.nodes t · (C + R.nodes t)
rename-bound cost (R.U i) C bound = C , solveℕ!
rename-bound cost (R.var i) C bound = subst (suc (cost i) ≤_) equality (suc-≤-suc (bound i))
  where equality : suc C ≡ 1 · (C + 1)
        equality = solveℕ!
rename-bound cost (R.pi A B) C bound = rename-join C (R.nodes A) (R.nodes B) _ _
  (rename-bound cost A (suc C) (raise cost bound))
  (rename-bound (lift-rename-work cost) B (suc C) (lifted-rename cost bound))
rename-bound cost (R.lam A b) C bound = rename-join C (R.nodes A) (R.nodes b) _ _
  (rename-bound cost A (suc C) (raise cost bound))
  (rename-bound (lift-rename-work cost) b (suc C) (lifted-rename cost bound))
rename-bound cost (R.app f x) C bound = rename-join C (R.nodes f) (R.nodes x) _ _
  (rename-bound cost f (suc C) (raise cost bound)) (rename-bound cost x (suc C) (raise cost bound))

shift-work : R.Raw Label n → Nat
shift-work t = rename-work (λ _ → 1) t
shift-bound : (t : R.Raw Label n) → shift-work t ≤ R.nodes t · (1 + R.nodes t)
shift-bound t = rename-bound (λ _ → 1) t 1 (λ _ → ≤-refl)

lift-replace-work : (σ : Fin m → R.Raw Label n) → (Fin m → Nat) → Fin (suc m) → Nat
lift-replace-work σ cost i = St.fin-cases (λ _ → Nat) i 1 (λ j → suc (cost j + shift-work (σ j)))
replace-work : (σ : Fin m → R.Raw Label n) → (Fin m → Nat) → R.Raw Label m → Nat
replace-work σ cost (R.U i) = 1
replace-work σ cost (R.var i) = suc (cost i)
replace-work σ cost (R.pi A B) = suc (replace-work σ cost A +
  replace-work (R.liftSubstitution σ) (lift-replace-work σ cost) B)
replace-work σ cost (R.lam A b) = suc (replace-work σ cost A +
  replace-work (R.liftSubstitution σ) (lift-replace-work σ cost) b)
replace-work σ cost (R.app f x) = suc (replace-work σ cost f + replace-work σ cost x)

replace-costed : (σ : Fin m → R.Raw Label n) (cost : Fin m → Nat) (t : R.Raw Label m) → R.Raw Label n × Nat
replace-costed σ cost t = R.replace σ t , replace-work σ cost t
replace-agrees : (σ : Fin m → R.Raw Label n) (cost : Fin m → Nat) (t : R.Raw Label m)
  → fst (replace-costed σ cost t) ≡ R.replace σ t
replace-agrees σ cost t = refl

lift-charge : Nat → Nat
lift-charge N = suc (N · (1 + N))

private
  charge-positive : (N : Nat) → 1 ≤ lift-charge N
  charge-positive N = suc-≤-suc zero-≤
  charge-monotone : {M N : Nat} → M ≤ N → lift-charge M ≤ lift-charge N
  charge-monotone p = suc-≤-suc (Bound.product-monotone p (≤-k+ p))
  cost-raise : {C N : Nat} (cost : Fin m → Nat) → (∀ i → cost i ≤ C)
    → ∀ i → cost i ≤ C + lift-charge N
  cost-raise cost bound i = ≤-trans (bound i) ≤SumLeft
  lifted-size : (σ : Fin m → R.Raw Label n) (N : Nat) → 1 ≤ N → (∀ i → R.nodes (σ i) ≤ N)
    → ∀ i → R.nodes (R.liftSubstitution σ i) ≤ N
  lifted-size σ N positive bound i = St.fin-cases (λ i → R.nodes (R.liftSubstitution σ i) ≤ N) i positive
    (λ j → subst (_≤ N) (sym (Size.nodes-rename fsuc (σ j))) (bound j))
  lifted-cost : (σ : Fin m → R.Raw Label n) (cost : Fin m → Nat) (N C : Nat)
    → (∀ i → R.nodes (σ i) ≤ N) → (∀ i → cost i ≤ C)
    → ∀ i → lift-replace-work σ cost i ≤ C + lift-charge N
  lifted-cost σ cost N C sizes costs i = St.fin-cases
    (λ i → lift-replace-work σ cost i ≤ C + lift-charge N) i
    (≤-trans (charge-positive N) ≤SumRight) old
    where
    old : (j : Fin _) → suc (cost j + shift-work (σ j)) ≤ C + lift-charge N
    old j = subst (suc (cost j + shift-work (σ j)) ≤_) equality
      (suc-≤-suc (≤-+-≤ (costs j) (≤-trans (shift-bound (σ j))
        (Bound.product-monotone (sizes j) (≤-k+ (sizes j))))))
      where equality : suc (C + N · (1 + N)) ≡ C + lift-charge N
            equality = solveℕ!

  replace-join : (N C a b x y : Nat) → x ≤ a · ((C + lift-charge N) + a · lift-charge N)
    → y ≤ b · ((C + lift-charge N) + b · lift-charge N)
    → suc (x + y) ≤ suc (a + b) · (C + suc (a + b) · lift-charge N)
  replace-join N C a b x y px py = join a b K x y one
    (≤-trans px (Bound.product-monotone {a = a} {b = a} ≤-refl room-a))
    (≤-trans py (Bound.product-monotone {a = b} {b = b} ≤-refl room-b))
    where
    L = lift-charge N
    K = C + suc (a + b) · L
    one : 1 ≤ K
    one = ≤-trans (charge-positive N) (≤-trans {m = L + (a + b) · L} {n = K} ≤SumLeft ≤SumRight)
    room-a : (C + L) + a · L ≤ K
    room-a = b · L , solveℕ!
    room-b : (C + L) + b · L ≤ K
    room-b = a · L , solveℕ!

replace-bound : (σ : Fin m → R.Raw Label n) (cost : Fin m → Nat) (t : R.Raw Label m) (N C : Nat)
  → 1 ≤ N → (∀ i → R.nodes (σ i) ≤ N) → (∀ i → cost i ≤ C)
  → replace-work σ cost t ≤ R.nodes t · (C + R.nodes t · lift-charge N)
replace-bound σ cost (R.U i) N C positive sizes costs =
  subst (1 ≤_) equality (≤-trans (charge-positive N) ≤SumRight)
  where equality : C + lift-charge N ≡ 1 · (C + 1 · lift-charge N)
        equality = solveℕ!
replace-bound σ cost (R.var i) N C positive sizes costs = subst (suc (cost i) ≤_) equality
  (≤-+-≤ (charge-positive N) (costs i))
  where equality : lift-charge N + C ≡ 1 · (C + 1 · lift-charge N)
        equality = solveℕ!
replace-bound σ cost (R.pi A B) N C positive sizes costs = replace-join N C (R.nodes A) (R.nodes B) _ _
  (replace-bound σ cost A N (C + lift-charge N) positive sizes (cost-raise {C = C} {N = N} cost costs))
  (replace-bound (R.liftSubstitution σ) (lift-replace-work σ cost) B N (C + lift-charge N)
    positive (lifted-size σ N positive sizes) (lifted-cost σ cost N C sizes costs))
replace-bound σ cost (R.lam A b) N C positive sizes costs = replace-join N C (R.nodes A) (R.nodes b) _ _
  (replace-bound σ cost A N (C + lift-charge N) positive sizes (cost-raise {C = C} {N = N} cost costs))
  (replace-bound (R.liftSubstitution σ) (lift-replace-work σ cost) b N (C + lift-charge N)
    positive (lifted-size σ N positive sizes) (lifted-cost σ cost N C sizes costs))
replace-bound σ cost (R.app f x) N C positive sizes costs = replace-join N C (R.nodes f) (R.nodes x) _ _
  (replace-bound σ cost f N (C + lift-charge N) positive sizes (cost-raise {C = C} {N = N} cost costs))
  (replace-bound σ cost x N (C + lift-charge N) positive sizes (cost-raise {C = C} {N = N} cost costs))

subst-work : R.Raw Label (suc n) → R.Raw Label n → Nat
subst-work b u = replace-work (R.single u) (λ _ → 1) b
subst-bound : (b : R.Raw Label (suc n)) (u : R.Raw Label n)
  → subst-work b u ≤ R.nodes b · (1 + R.nodes b · lift-charge (R.nodes u))
subst-bound b u = replace-bound (R.single u) (λ _ → 1) b (R.nodes u) 1 (Size.nodes-positive u)
  (λ i → St.fin-cases (λ i → R.nodes (R.single u i) ≤ R.nodes u) i ≤-refl (λ _ → Size.nodes-positive u))
  (λ _ → ≤-refl)

contract-work : R.Raw Label n → R.Raw Label n → Nat
contract-work (R.lam A b) u = suc (subst-work b u)
contract-work (R.U i) u = 1
contract-work (R.var i) u = 1
contract-work (R.pi A B) u = 1
contract-work (R.app f x) u = 1

contract-charge : Nat → Nat
contract-charge N = suc (N · (1 + N · lift-charge N))

private
  contract-monotone : {M N : Nat} → M ≤ N → contract-charge M ≤ contract-charge N
  contract-monotone p = suc-≤-suc (Bound.product-monotone p
    (≤-k+ (Bound.product-monotone p (charge-monotone p))))
  contract-bound : (f u : R.Raw Label n) (N : Nat) → R.nodes f ≤ N → R.nodes u ≤ N
    → contract-work f u ≤ contract-charge N
  contract-bound (R.U i) u N hf hu = suc-≤-suc zero-≤
  contract-bound (R.var i) u N hf hu = suc-≤-suc zero-≤
  contract-bound (R.pi A B) u N hf hu = suc-≤-suc zero-≤
  contract-bound (R.app f x) u N hf hu = suc-≤-suc zero-≤
  contract-bound (R.lam A b) u N hf hu = suc-≤-suc (≤-trans (subst-bound b u)
    (Bound.product-monotone hb (≤-k+ (Bound.product-monotone hb (charge-monotone hu)))))
    where
    hb : R.nodes b ≤ N
    hb = ≤-trans (≤-suc ≤SumRight) hf

-- One node dispatch, both recursive calls, and the actual contraction work.
greedy-work : R.Raw Label n → Nat
greedy-work (R.U i) = 1
greedy-work (R.var i) = 1
greedy-work (R.pi A B) = suc (greedy-work A + greedy-work B)
greedy-work (R.lam A b) = suc (greedy-work A + greedy-work b)
greedy-work (R.app f x) = suc (greedy-work f + greedy-work x + contract-work (R.greedy f) (R.greedy x))
greedy-costed : (t : R.Raw Label n) → R.Raw Label n × Nat
greedy-costed t = R.greedy t , greedy-work t
greedy-agrees : (t : R.Raw Label n) → fst (greedy-costed t) ≡ R.greedy t
greedy-agrees t = refl

step-rate : Nat → Nat
step-rate n = 2 · contract-charge (2 ^ n)
step-cost : Nat → Nat
step-cost n = n · step-rate n

private
  rate-positive : (n : Nat) → 1 ≤ step-rate n
  rate-positive n = ≤-trans {m = contract-charge (2 ^ n)} {n = step-rate n} (suc-≤-suc zero-≤) ≤SumLeft
  rate-monotone : {m n : Nat} → m ≤ n → step-rate m ≤ step-rate n
  rate-monotone p = Bound.product-monotone {a = 2} {b = 2} ≤-refl
    (contract-monotone (Bound.power-exponent-monotone 2 (1 , refl) p))
  extra-join : (a b P x y c : Nat) → 1 ≤ P → x ≤ a · (2 · P) → y ≤ b · (2 · P) → c ≤ P
    → suc (x + y + c) ≤ suc (a + b) · (2 · P)
  extra-join a b P x y c positive px py pc = subst (suc (x + y + c) ≤_) target
    (subst (_≤ (2 · P + (a · (2 · P) + b · (2 · P)))) source
      (≤-+-≤ root (≤-+-≤ px py)))
    where
    twice : P + P ≡ 2 · P
    twice = solveℕ!
    root : suc c ≤ 2 · P
    root = subst (suc c ≤_) twice (≤-+-≤ positive pc)
    source : suc c + (x + y) ≡ suc (x + y + c)
    source = solveℕ!
    target : 2 · P + (a · (2 · P) + b · (2 · P)) ≡ suc (a + b) · (2 · P)
    target = solveℕ!

step-monotone : {m n : Nat} → m ≤ n → step-cost m ≤ step-cost n
step-monotone p = Bound.product-monotone p (rate-monotone p)

greedy-bound : (t : R.Raw Label n) → greedy-work t ≤ step-cost (R.nodes t)
greedy-bound (R.U i) = subst (1 ≤_) (sym one) (rate-positive 1)
  where one : 1 · step-rate 1 ≡ step-rate 1
        one = solveℕ!
greedy-bound (R.var i) = subst (1 ≤_) (sym one) (rate-positive 1)
  where one : 1 · step-rate 1 ≡ step-rate 1
        one = solveℕ!
greedy-bound (R.pi A B) = join (R.nodes A) (R.nodes B) (step-rate (R.nodes (R.pi A B))) _ _
  (rate-positive (suc (R.nodes A + R.nodes B))) (≤-trans (greedy-bound A) (Bound.product-monotone {a = R.nodes A} {b = R.nodes A}
    ≤-refl (rate-monotone {m = R.nodes A} {n = suc (R.nodes A + R.nodes B)} (≤-suc ≤SumLeft))))
  (≤-trans (greedy-bound B) (Bound.product-monotone {a = R.nodes B} {b = R.nodes B}
    ≤-refl (rate-monotone {m = R.nodes B} {n = suc (R.nodes A + R.nodes B)} (≤-suc ≤SumRight))))
greedy-bound (R.lam A b) = join (R.nodes A) (R.nodes b) (step-rate (R.nodes (R.lam A b))) _ _
  (rate-positive (suc (R.nodes A + R.nodes b))) (≤-trans (greedy-bound A) (Bound.product-monotone {a = R.nodes A} {b = R.nodes A}
    ≤-refl (rate-monotone {m = R.nodes A} {n = suc (R.nodes A + R.nodes b)} (≤-suc ≤SumLeft))))
  (≤-trans (greedy-bound b) (Bound.product-monotone {a = R.nodes b} {b = R.nodes b}
    ≤-refl (rate-monotone {m = R.nodes b} {n = suc (R.nodes A + R.nodes b)} (≤-suc ≤SumRight))))
greedy-bound (R.app f x) = extra-join (R.nodes f) (R.nodes x) (contract-charge N) _ _ _
  (suc-≤-suc zero-≤)
  (≤-trans (greedy-bound f) (Bound.product-monotone {a = R.nodes f} {b = R.nodes f} ≤-refl (rate-monotone left)))
  (≤-trans (greedy-bound x) (Bound.product-monotone {a = R.nodes x} {b = R.nodes x} ≤-refl (rate-monotone right)))
  (contract-bound (R.greedy f) (R.greedy x) N
    (≤-trans (Size.greedy-size f) (Bound.power-exponent-monotone 2 (1 , refl) left))
    (≤-trans (Size.greedy-size x) (Bound.power-exponent-monotone 2 (1 , refl) right)))
  where
  N = 2 ^ R.nodes (R.app f x)
  left : R.nodes f ≤ R.nodes (R.app f x)
  left = ≤-suc ≤SumLeft
  right : R.nodes x ≤ R.nodes (R.app f x)
  right = ≤-suc ≤SumRight

rounds-work : Nat → R.Raw Label n → Nat
rounds-work zero t = 1
rounds-work (suc d) t = suc (greedy-work t + rounds-work d (R.greedy t))
rounds-costed : (d : Nat) (t : R.Raw Label n) → R.Raw Label n × Nat
rounds-costed d t = R.rounds d t , rounds-work d t
rounds-agrees : (d : Nat) (t : R.Raw Label n) → fst (rounds-costed d t) ≡ R.rounds d t
rounds-agrees d t = refl

rounds-budget : Nat → Nat → Nat
rounds-budget d n = suc d · (1 + step-cost (Bound.tower d n))

private
  rounds-zero : (c : Nat) → 1 ≤ 1 · (1 + c)
  rounds-zero c = c , solveℕ!
  rounds-sum : (d c : Nat) → suc c + suc d · (1 + c) ≡ suc (suc d) · (1 + c)
  rounds-sum d c = solveℕ!
  tower-feed : (d n : Nat) → Bound.tower d (2 ^ n) ≡ Bound.tower (suc d) n
  tower-feed zero n = refl
  tower-feed (suc d) n = cong (2 ^_) (tower-feed d n)

rounds-bound : (d : Nat) (t : R.Raw Label n) → rounds-work d t ≤ rounds-budget d (R.nodes t)
rounds-bound zero t = rounds-zero (step-cost (R.nodes t))
rounds-bound (suc d) t = subst (suc (greedy-work t + rounds-work d (R.greedy t)) ≤_) equation
  (≤-+-≤ (suc-≤-suc head) tail)
  where
  limit = Bound.tower (suc d) (R.nodes t)
  head : greedy-work t ≤ step-cost limit
  head = ≤-trans (greedy-bound t) (step-monotone (Bound.seed-bound (suc d) (R.nodes t)))
  after : Bound.tower d (R.nodes (R.greedy t)) ≤ limit
  after = subst (Bound.tower d (R.nodes (R.greedy t)) ≤_) (tower-feed d (R.nodes t))
    (Bound.tower-monotone d (Size.greedy-size t))
  tail : rounds-work d (R.greedy t) ≤ suc d · (1 + step-cost limit)
  tail = ≤-trans (rounds-bound d (R.greedy t))
    (Bound.product-monotone {a = suc d} {b = suc d} ≤-refl (≤-k+ (step-monotone after)))
  equation : suc (step-cost limit) + suc d · (1 + step-cost limit) ≡ rounds-budget (suc d) (R.nodes t)
  equation = rounds-sum d (step-cost limit)

-- This is a fixed polynomial in 2^n. Thus rounds-budget has fixed tower
-- height whenever the semantic redex budget d is fixed independently of n.
private
  quartic : (x : Nat) → contract-charge x ≡ 1 + x + x · x + x · x · x + x · x · x · x
  quartic x = solveℕ!
step-cost-formula : (n : Nat) → step-cost n ≡ n · (2 ·
  (1 + 2 ^ n + (2 ^ n) · (2 ^ n) + (2 ^ n) · (2 ^ n) · (2 ^ n) +
    (2 ^ n) · (2 ^ n) · (2 ^ n) · (2 ^ n)))
step-cost-formula n = cong (λ v → n · (2 · v)) (quartic (2 ^ n))
