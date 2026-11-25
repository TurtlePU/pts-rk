{-# OPTIONS --cubical --safe --guardedness #-}
module FragmentOperationBounds where

-- Computable input-grade-only envelopes for the ACTUAL direct operations.
-- Finite maxima range over raw data, never over typing proofs or outputs of
-- the particular supplied input. This is deliberately loose, not efficient.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Maybe using (Maybe; just; nothing; rec)
open import FragmentFiniteLists
open import CombinatoryCodeHeight using (max-left; max-right; max-least)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalContextData as Context
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalOperations as Pure
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as Views
import FragmentCodeBounds as Bound
import FragmentCodeEnumeration as Enum
module Code = A.Syntax A.CatalogueAtom
private variable n g : Nat

record Input (n : Nat) : Set where
  constructor input
  field
    environment : C.Context n
    domain-rank family-rank : Nat
    domain : Code.Code n
    body : Code.Code (suc n)
    function-code argument-code : Code.Code n

environments : (n h : Nat) → List (C.Context n)
environments n h = functions n (combine _,_ (numbers h) (Enum.codes n h))

inputs : (n h : Nat) → List (Input n)
inputs n h = bind (environments n h) λ Γ →
  bind (numbers h) λ a → bind (numbers h) λ b →
  bind (Enum.codes n h) λ D → bind (Enum.codes (suc n) h) λ B →
  bind (Enum.codes n h) λ f → map (input Γ a b D B f) (Enum.codes n h)

private
  environments-cover : (n h : Nat) (Γ : C.Context n)
    → (∀ i → (fst (Γ i) ≤ h) × (Bound.measure (snd (Γ i)) ≤ h))
    → Γ ∈ environments n h
  environments-cover n h Γ p = function n _ Γ λ i →
    combined _,_ (number h (fst (Γ i)) (fst (p i))) (Enum.covers (snd (Γ i)) (snd (p i)))

  inputs-cover : (n h : Nat) (Γ : C.Context n) (a b : Nat)
    (D : Code.Code n) (B : Code.Code (suc n)) (f x : Code.Code n)
    → (∀ i → (fst (Γ i) ≤ h) × (Bound.measure (snd (Γ i)) ≤ h))
    → a ≤ h → b ≤ h → Bound.measure D ≤ h → Bound.measure B ≤ h
    → Bound.measure f ≤ h → Bound.measure x ≤ h
    → input Γ a b D B f x ∈ inputs n h
  inputs-cover n h Γ a b D B f x pΓ pa pb pD pB pf px =
    bound _ (environments-cover n h Γ pΓ)
      (bound _ (number h a pa) (bound _ (number h b pb)
        (bound _ (Enum.covers D pD) (bound _ (Enum.covers B pB)
          (bound _ (Enum.covers f pf) (mapped (input Γ a b D B f) (Enum.covers x px)))))))

output-measure : Input n → Nat
output-measure (input Γ a b D B f x) = max
  (Bound.measure (Pure.apply Γ a b D B f x)) (Bound.measure (Pure.instantiate Γ a B x))

scope-envelope : Nat → Nat → Nat
scope-envelope n h = maximum output-measure (inputs n h)

allowance : Nat → Nat
allowance g = max g (Bound.environment-budget g)

operation-envelope : Nat → Nat
operation-envelope g = max g (maximum (λ n → scope-envelope n (allowance g)) (numbers g))

operation-bound : (Γ : Context.Telescope n) (a b : Nat)
  (D : Code.Code n) (B : Code.Code (suc n)) (f x : Code.Code n)
  → Bound.telescope-measure Γ ≤ g → a ≤ g → b ≤ g
  → Bound.measure D ≤ g → Bound.measure B ≤ g → Bound.measure f ≤ g → Bound.measure x ≤ g
  → (Bound.measure (Pure.apply (Context.declarations Γ) a b D B f x) ≤ operation-envelope g) ×
    (Bound.measure (Pure.instantiate (Context.declarations Γ) a B x) ≤ operation-envelope g)
operation-bound {n = n} {g = g} Γ a b D B f x pΓ pa pb pD pB pf px =
  ≤-trans (max-left _ _) all , ≤-trans (max-right _ _) all
  where
  room : g ≤ allowance g
  room = max-left g (Bound.environment-budget g)
  env : ∀ i → (fst (Context.declarations Γ i) ≤ allowance g) ×
    (Bound.measure (snd (Context.declarations Γ i)) ≤ allowance g)
  env i = ≤-trans (fst (Bound.environment-bounded Γ pΓ i)) room ,
    ≤-trans (snd (Bound.environment-bounded Γ pΓ i)) (max-right g (Bound.environment-budget g))
  member : input (Context.declarations Γ) a b D B f x ∈ inputs n (allowance g)
  member = inputs-cover n (allowance g) (Context.declarations Γ) a b D B f x env
    (≤-trans pa room) (≤-trans pb room) (≤-trans pD room) (≤-trans pB room)
    (≤-trans pf room) (≤-trans px room)
  all : output-measure (input (Context.declarations Γ) a b D B f x) ≤ operation-envelope g
  all = ≤-trans (maximum-bound output-measure member)
    (≤-trans (maximum-bound (λ n → scope-envelope n (allowance g))
      (number g n (≤-trans (Bound.telescope-scope Γ) pΓ)))
      (max-right g _))

-- Extracted dependent classifiers may be larger than their enclosing
-- representation. Their bound is computed over the finite classifier list.
parts-measure : H.Product n → Nat
parts-measure (H.product a b D B) = max a (max b (max (Bound.measure D) (Bound.measure B)))

view-measure : Code.Code n → Nat
view-measure t = rec zero parts-measure (H.product-view t)

parts-grade : Nat → Nat
parts-grade g = maximum (λ n → maximum view-measure (Enum.codes n g)) (numbers g)

parts-bound : (t : Code.Code n) (a b : Nat) (D : Code.Code n) (B : Code.Code (suc n))
  → n ≤ g → Bound.measure t ≤ g → H.product-view t ≡ just (H.product a b D B)
  → (a ≤ parts-grade g) × ((b ≤ parts-grade g) ×
    ((Bound.measure D ≤ parts-grade g) × (Bound.measure B ≤ parts-grade g)))
parts-bound {n = n} {g = g} t a b D B pn pt view =
  ≤-trans (max-left a _) all ,
  ≤-trans (≤-trans (max-left b _) (max-right a _)) all ,
  ≤-trans (≤-trans (≤-trans (max-left (Bound.measure D) (Bound.measure B)) (max-right b _)) (max-right a _)) all ,
  ≤-trans (≤-trans (≤-trans (max-right (Bound.measure D) (Bound.measure B)) (max-right b _)) (max-right a _)) all
  where
  all : parts-measure (H.product a b D B) ≤ parts-grade g
  all = subst (_≤ parts-grade g) (cong (rec zero parts-measure) view)
    (≤-trans (maximum-bound view-measure (Enum.covers t pt))
      (maximum-bound (λ n → maximum view-measure (Enum.codes n g)) (number g n pn)))

base-application-grade : Nat → Nat
base-application-grade g = operation-envelope (max g (parts-grade g))

-- Prefix maxima make grade monotonicity independent of enumeration order.
cumulative : (Nat → Nat) → Nat → Nat
cumulative f zero = f zero
cumulative f (suc g) = max (cumulative f g) (f (suc g))

cumulative-includes : (f : Nat → Nat) (g : Nat) → f g ≤ cumulative f g
cumulative-includes f zero = ≤-refl
cumulative-includes f (suc g) = max-right (cumulative f g) (f (suc g))

private
  cumulative-gap : (f : Nat → Nat) (k g : Nat) → cumulative f g ≤ cumulative f (k + g)
  cumulative-gap f zero g = ≤-refl
  cumulative-gap f (suc k) g = ≤-trans (cumulative-gap f k g)
    (max-left (cumulative f (k + g)) (f (suc (k + g))))

cumulative-monotone : (f : Nat → Nat) {g h : Nat} → g ≤ h → cumulative f g ≤ cumulative f h
cumulative-monotone f {g} {h} (k , p) =
  subst (cumulative f g ≤_) (cong (cumulative f) p) (cumulative-gap f k g)

application-grade : Nat → Nat → Nat
application-grade gf gx = cumulative base-application-grade (max gf gx)

application-monotone : {gf gx hf hx : Nat} → gf ≤ hf → gx ≤ hx
  → application-grade gf gx ≤ application-grade hf hx
application-monotone {gf} {gx} {hf} {hx} pf px = cumulative-monotone base-application-grade
  (max-least (≤-trans pf (max-left hf hx)) (≤-trans px (max-right hf hx)))

application-context-bound : (gf gx : Nat) → max gf gx ≤ application-grade gf gx
application-context-bound gf gx = ≤-trans (max-left joined (parts-grade joined))
  (≤-trans (max-left (max joined (parts-grade joined)) _)
    (cumulative-includes base-application-grade joined))
  where joined = max gf gx

-- The function's bounded CLASSIFIER supplies every domain/family/rank
-- bound. No separate output-size or extracted-body bound is a premise.
application-bound : (Γ : Context.Telescope n) (a b : Nat)
  (D : Code.Code n) (B : Code.Code (suc n)) (f x : Code.Code n)
  → Bound.telescope-measure Γ ≤ g
  → Bound.measure (Atom.product (Context.declarations Γ) a b D B) ≤ g
  → Bound.measure f ≤ g → Bound.measure x ≤ g
  → (Bound.measure (Pure.apply (Context.declarations Γ) a b D B f x)
        ≤ operation-envelope (max g (parts-grade g))) ×
    (Bound.measure (Pure.instantiate (Context.declarations Γ) a B x)
        ≤ operation-envelope (max g (parts-grade g)))
application-bound {g = g} Γ a b D B f x pΓ pT pf px =
  operation-bound Γ a b D B f x (≤-trans pΓ (max-left g (parts-grade g)))
    (≤-trans (fst pieces) more) (≤-trans (fst (snd pieces)) more)
    (≤-trans (fst (snd (snd pieces))) more) (≤-trans (snd (snd (snd pieces))) more)
    (≤-trans pf (max-left g (parts-grade g))) (≤-trans px (max-left g (parts-grade g)))
  where
  pieces = parts-bound (Atom.product (Context.declarations Γ) a b D B) a b D B
    (≤-trans (Bound.telescope-scope Γ) pΓ) pT (Views.product-product (Context.declarations Γ) a b D B)
  more : parts-grade g ≤ max g (parts-grade g)
  more = max-right g (parts-grade g)

graded-application : (gf gx : Nat) (Γ : Context.Telescope n) (a b : Nat)
  (D : Code.Code n) (B : Code.Code (suc n)) (f x : Code.Code n)
  → Bound.telescope-measure Γ ≤ max gf gx
  → Bound.measure (Atom.product (Context.declarations Γ) a b D B) ≤ gf
  → Bound.measure f ≤ gf → Bound.measure x ≤ gx
  → (Bound.measure (Pure.apply (Context.declarations Γ) a b D B f x) ≤ application-grade gf gx) ×
    ((Bound.measure (Pure.instantiate (Context.declarations Γ) a B x) ≤ application-grade gf gx) ×
    ((b ≤ application-grade gf gx) × (Bound.telescope-measure Γ ≤ application-grade gf gx)))
graded-application gf gx Γ a b D B f x pΓ pT pf px =
  ≤-trans (fst bounds) final , ≤-trans (snd bounds) final ,
  ≤-trans (fst (snd pieces)) rank-final , ≤-trans pΓ (application-context-bound gf gx)
  where
  joined = max gf gx
  raised-type = ≤-trans pT (max-left gf gx)
  bounds = application-bound Γ a b D B f x pΓ raised-type
    (≤-trans pf (max-left gf gx)) (≤-trans px (max-right gf gx))
  final : base-application-grade joined ≤ application-grade gf gx
  final = cumulative-includes base-application-grade joined
  pieces = parts-bound (Atom.product (Context.declarations Γ) a b D B) a b D B
    (≤-trans (Bound.telescope-scope Γ) pΓ) raised-type (Views.product-product (Context.declarations Γ) a b D B)
  rank-final : parts-grade joined ≤ application-grade gf gx
  rank-final = ≤-trans (max-right joined (parts-grade joined))
    (≤-trans (max-left (max joined (parts-grade joined)) _) final)

instantiation-grade : Nat → Nat
instantiation-grade g = cumulative operation-envelope g

instantiation-bound : (Γ : Context.Telescope n) (a : Nat) (B : Code.Code (suc n)) (x : Code.Code n)
  → Bound.telescope-measure Γ ≤ g → a ≤ g → Bound.measure B ≤ g → Bound.measure x ≤ g
  → Bound.measure (Pure.instantiate (Context.declarations Γ) a B x) ≤ instantiation-grade g
instantiation-bound {g = g} Γ a B x pΓ pa pB px =
  ≤-trans (snd (operation-bound Γ a zero x B x x pΓ pa zero-≤ px pB px px))
    (cumulative-includes operation-envelope g)

instantiation-monotone : {g h : Nat} → g ≤ h → instantiation-grade g ≤ instantiation-grade h
instantiation-monotone = cumulative-monotone operation-envelope
