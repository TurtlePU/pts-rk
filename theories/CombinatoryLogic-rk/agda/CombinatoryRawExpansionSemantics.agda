{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawExpansionSemantics where

-- The semantic family for genuine raw expansion typing. It accepts arbitrary
-- first-order fields and beta intermediates; source contexts are interpreted
-- under total environments whose actual declarations are independently typed.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma.Base using (_×_)
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionActions as A
import CombinatoryDataTree as D
open import CombinatoryRawExpansionData
private variable n : Nat

expand : Environment n → D.Tree → E.Shape n
expand ν t = read ν (decode t)

Valid : E.Context n → Environment n → D.Tree → Set
Valid Γ ν D.leaf = Unit
Valid Γ ν (D.node A g) = E.Typing Γ (ν zero) (expand (λ i → ν (suc i)) A)
  × Valid Γ (λ i → ν (suc i)) g

weaken-valid : {Γ : E.Context n} {A : E.Shape n}
  (ν : Environment n) (g : D.Tree) → Valid Γ ν g
  → Valid (E.extend Γ A) (λ i → R.shift (ν i)) g
weaken-valid ν D.leaf h = tt
weaken-valid {Γ = Γ} {A} ν (D.node B g) h =
  subst (E.Typing (E.extend Γ A) (R.shift (ν zero)))
    (read-rename fsuc (λ i → ν (suc i)) (decode B)) (A.weakening (fst h))
  , weaken-valid (λ i → ν (suc i)) g (snd h)

extend-valid : {Γ : E.Context n} (ν : Environment n) (g A : D.Tree)
  → Valid Γ ν g → Valid (E.extend Γ (expand ν A)) (lift ν) (D.node A g)
extend-valid {Γ = Γ} ν g A h =
  subst (E.Typing (E.extend Γ (expand ν A)) (R.var fzero))
    (read-rename fsuc ν (decode A)) (E.free fzero)
  , weaken-valid ν g h

Frame : Set
Frame = Σ Nat E.Context

extend-frame : Frame → D.Tree → Frame
extend-frame (n , Γ) A = suc n , E.extend Γ (expand (canonical n) A)

frame : D.Tree → Frame
frame D.leaf = zero , E.empty
frame (D.node A g) = extend-frame (frame g) A

valid-frame : (g : D.Tree) → Valid (snd (frame g)) (canonical (fst (frame g))) g
valid-frame D.leaf = tt
valid-frame (D.node A g) =
  subst (E.Typing (E.extend (snd (frame g)) (expand (canonical (fst (frame g))) A)) (R.var fzero))
    (read-rename fsuc (canonical (fst (frame g))) (decode A)) (E.free fzero)
  , weaken-valid (canonical (fst (frame g))) g (valid-frame g)

WellFormed : D.Tree → Set
WellFormed g = E.WellFormed (snd (frame g))

TypedSub : D.Tree → D.Tree → D.Tree → Set
TypedSub g d ts = ∀ {n} (Γ : E.Context n) (ν : Environment n)
  → Valid Γ ν g → Valid Γ (λ i → read ν (tuple ts i)) d

Equal Step : D.Tree → D.Tree → Set
Equal t u = ∀ {n} (ν : Environment n) → E.Equal (expand ν t) (expand ν u)
Step t u = ∀ {n} (ν : Environment n) → E.Equal (expand ν t) (expand ν u)

Typed : D.Tree → D.Tree → D.Tree → Set
Typed g t T = ∀ {n} (Γ : E.Context n) (ν : Environment n)
  → Valid Γ ν g → E.Typing Γ (expand ν t) (expand ν T)

Lookup : D.Tree → D.Tree → D.Tree → Set
Lookup g i T = ∀ {n} (Γ : E.Context n) (ν : Environment n)
  → Valid Γ ν g → E.Typing Γ (ν (number i)) (expand ν T)

RenLookup : D.Tree → D.Tree → D.Tree → Set
RenLookup e i j = ren-env e (number i) ≡ number j
Renamed : D.Tree → D.Tree → D.Tree → Set
Renamed e t u = rename (ren-env e) (decode t) ≡ decode u
SubLookup : D.Tree → D.Tree → D.Tree → Set
SubLookup e i t = substitution e (number i) ≡ decode t
Replaced : D.Tree → D.Tree → D.Tree → Set
Replaced e t u = replace (substitution e) (decode t) ≡ decode u

pattern n0 = zero
pattern n1 = suc n0
pattern n2 = suc n1
pattern n3 = suc n2
pattern n4 = suc n3
pattern n5 = suc n4
pattern n6 = suc n5
pattern n7 = suc n6
pattern n8 = suc n7
pattern n9 = suc n8
pattern n10 = suc n9
pattern n11 = suc n10
pattern n12 = suc n11
pattern n13 = suc n12
pattern n14 = suc n13
pattern n15 = suc n14
pattern n16 = suc n15
pattern n17 = suc n16
pattern n18 = suc n17
pattern n19 = suc n18
pattern n20 = suc n19
pattern n21 = suc n20
pattern n22 = suc n21
pattern n23 = suc n22
pattern n24 = suc n23
pattern n25 = suc n24

meaning : Nat → D.Tree → Set
meaning n10 (D.node a (D.node b (D.node r D.leaf))) = max (number a) (number b) ≡ number r
meaning n16 (D.node e (D.node i (D.node j D.leaf))) = RenLookup e i j
meaning n17 (D.node e (D.node t (D.node u D.leaf))) = Renamed e t u
meaning n18 (D.node e (D.node i (D.node t D.leaf))) = SubLookup e i t
meaning n19 (D.node e (D.node t (D.node u D.leaf))) = Replaced e t u
meaning n20 (D.node g (D.node i (D.node t D.leaf))) = Lookup g i t
meaning n21 (D.node t (D.node u D.leaf)) = Step t u
meaning n22 (D.node t (D.node u D.leaf)) = Equal t u
meaning n23 (D.node g (D.node t (D.node a D.leaf))) = Typed g t a
meaning n24 (D.node g D.leaf) = WellFormed g
meaning n25 (D.node g (D.node d (D.node e D.leaf))) = TypedSub g d e
meaning _ _ = Unit

Semantic : D.Tree → Set
Semantic D.leaf = Unit
Semantic (D.node h fields) = meaning (number h) fields
