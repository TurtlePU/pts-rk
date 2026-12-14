{-# OPTIONS --cubical --safe --guardedness #-}
module FragmentCodeBounds where

-- A diagonal grade counts the ACTUAL unary representation, including every
-- annotation, universe/rank parameter, de Bruijn index and exposure position.
-- The telescope grade additionally counts scope and every declaration rank.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CatalogueBasis as B
import CatalogueStages as S
import CatalogueRankBounds as R
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalContextData as Context
import CombinatoryCodePayload as Payload
import CombinatoryCodeLevels as L
import CombinatoryFullMeasure as Full
open import CombinatoryCodeHeight using (max-left; max-right; max-least)
open import FiniteBounds using (product-monotone)
module Code = A.Syntax A.CatalogueAtom
private variable n r g : Nat

measure : Code.Code n → Nat
measure = Payload.size

private
  up : ∀ {a b} → a ≤ b → a ≤ suc b
  up p = ≤-trans p ≤-sucℕ
  pair-bounds : (a b : Nat) → (a ≤ suc (suc a + suc b)) × (b ≤ suc (suc a + suc b))
  pair-bounds a b = (3 + b , solveℕ!) , (3 + a , solveℕ!)
  triple-bounds : (a b c : Nat) → (a ≤ suc (suc a + (suc b + suc c))) ×
    ((b ≤ suc (suc a + (suc b + suc c))) × (c ≤ suc (suc a + (suc b + suc c))))
  triple-bounds a b c = (4 + b + c , solveℕ!) ,
    (4 + a + c , solveℕ!) , (4 + a + b , solveℕ!)

  tail-bound : (h k e d : Nat) → d ≤ suc (h + (suc k + (suc e + suc d)))
  tail-bound h k e d = 4 + h + k + e , solveℕ!
  padding : (a b t : Nat) → t ≤ suc a + (suc b + t)
  padding a b t = 2 + a + b , solveℕ!
  six-bounds : (a b d e f x : Nat)
    → (a ≤ suc (suc a + (suc b + (d + (e + (f + x)))))) ×
      ((b ≤ suc (suc a + (suc b + (d + (e + (f + x)))))) ×
      ((d ≤ suc (suc a + (suc b + (d + (e + (f + x)))))) ×
      ((e ≤ suc (suc a + (suc b + (d + (e + (f + x)))))) ×
      ((f ≤ suc (suc a + (suc b + (d + (e + (f + x)))))) ×
        (x ≤ suc (suc a + (suc b + (d + (e + (f + x))))))))))
  six-bounds a b d e f x =
    (3 + b + d + e + f + x , solveℕ!) ,
    (3 + a + d + e + f + x , solveℕ!) ,
    (3 + a + b + e + f + x , solveℕ!) ,
    (3 + a + b + d + f + x , solveℕ!) ,
    (3 + a + b + d + e + x , solveℕ!) ,
    (3 + a + b + d + e + f , solveℕ!)

basis-bounded : (h : B.Atom) → R.Parameters h (Payload.basis-size h)
basis-bounded (B.K a b) = pair-bounds a b
basis-bounded (B.P a b) = pair-bounds a b
basis-bounded (B.S a b c) = triple-bounds a b c
basis-bounded (B.I1 a) = up ≤-sucℕ
basis-bounded (B.I6 a b) = pair-bounds a b
basis-bounded (B.I7 a b) = pair-bounds a b
basis-bounded (B.P3 a b c) = triple-bounds a b c

scheme-bounded : (s : S.Scheme) → L.SchemeBound (Payload.scheme-size s) s
scheme-bounded (S.full h e) = L.parameters-monotone h (up ≤SumLeft) (basis-bounded h)
scheme-bounded (S.sort-tail h k e d) =
  L.parameters-monotone h (up ≤SumLeft) (basis-bounded h) ,
  tail-bound (Payload.basis-size h) (S.index k) (S.index e) d
scheme-bounded (S.domain-prefix h j e) = L.parameters-monotone h (up ≤SumLeft) (basis-bounded h)

atom-bounded : (h : A.CatalogueAtom) → L.AtomBound (Payload.atom-size h) h
atom-bounded (A.base (A.K a b)) = L.parameters-monotone (B.K a b) ≤-sucℕ (basis-bounded (B.K a b))
atom-bounded (A.base (A.P a b)) = L.parameters-monotone (B.P a b) ≤-sucℕ (basis-bounded (B.P a b))
atom-bounded (A.base (A.S a b c)) = L.parameters-monotone (B.S a b c) ≤-sucℕ (basis-bounded (B.S a b c))
atom-bounded (A.classifier h) = L.parameters-monotone h ≤-sucℕ (basis-bounded h)
atom-bounded (A.stage s) = L.scheme-monotone s ≤-sucℕ (scheme-bounded s)
atom-bounded (A.I1 a) = basis-bounded (B.I1 a)
atom-bounded (A.I6 a b) = basis-bounded (B.I6 a b)
atom-bounded (A.I7 a b) = basis-bounded (B.I7 a b)
atom-bounded (A.P3 a b c) = basis-bounded (B.P3 a b c)

application-bounds : (a b : Nat) (D E f x : Code.Code n)
  → (a ≤ measure (Code.application a b D E f x)) ×
    ((b ≤ measure (Code.application a b D E f x)) ×
    ((measure D ≤ measure (Code.application a b D E f x)) ×
    ((measure E ≤ measure (Code.application a b D E f x)) ×
    ((measure f ≤ measure (Code.application a b D E f x)) ×
      (measure x ≤ measure (Code.application a b D E f x))))))
application-bounds a b D E f x = six-bounds a b (measure D) (measure E) (measure f) (measure x)

levels-bounded : (t : Code.Code n) → L.Levels (measure t) t
levels-bounded (Code.universe i) = up ≤-sucℕ
levels-bounded (Code.atom h) = L.atom-monotone h ≤-sucℕ (atom-bounded h)
levels-bounded (Code.var i) = tt
levels-bounded (Code.application a b D E f x) = pa , pb ,
  L.levels-monotone D pD (levels-bounded D) , L.levels-monotone E pE (levels-bounded E) ,
  L.levels-monotone f pf (levels-bounded f) , L.levels-monotone x px (levels-bounded x)
  where
  bounds = application-bounds a b D E f x
  pa = fst bounds
  pb = fst (snd bounds)
  pD = fst (snd (snd bounds))
  pE = fst (snd (snd (snd bounds)))
  pf = fst (snd (snd (snd (snd bounds))))
  px = snd (snd (snd (snd (snd bounds))))

size-bounded : (t : Code.Code n) → Full.size t ≤ measure t
size-bounded (Code.universe i) = suc-≤-suc zero-≤
size-bounded (Code.atom h) = suc-≤-suc zero-≤
size-bounded (Code.var i) = suc-≤-suc zero-≤
size-bounded (Code.application a b D E f x) = suc-≤-suc
  (≤-trans (≤-+-≤ (size-bounded D) (≤-+-≤ (size-bounded E) (≤-+-≤ (size-bounded f) (size-bounded x))))
    (padding a b (measure D + (measure E + (measure f + measure x)))))

telescope-measure : Context.Telescope n → Nat
telescope-measure Context.empty = zero
telescope-measure (Context.extend Γ r D) = suc (max (telescope-measure Γ) (max r (measure D)))

telescope-parent : (Γ : Context.Telescope n) (r : Nat) (D : Code.Code n)
  → telescope-measure Γ ≤ telescope-measure (Context.extend Γ r D)
telescope-parent Γ r D = up (max-left (telescope-measure Γ) (max r (measure D)))
telescope-rank : (Γ : Context.Telescope n) (r : Nat) (D : Code.Code n)
  → r ≤ telescope-measure (Context.extend Γ r D)
telescope-rank Γ r D = up (≤-trans (max-left r (measure D)) (max-right (telescope-measure Γ) (max r (measure D))))
telescope-declaration : (Γ : Context.Telescope n) (r : Nat) (D : Code.Code n)
  → measure D ≤ telescope-measure (Context.extend Γ r D)
telescope-declaration Γ r D = up (≤-trans (max-right r (measure D)) (max-right (telescope-measure Γ) (max r (measure D))))
telescope-scope : (Γ : Context.Telescope n) → n ≤ telescope-measure Γ
telescope-scope Context.empty = ≤-refl
telescope-scope (Context.extend Γ r D) = suc-≤-suc (≤-trans (telescope-scope Γ) (max-left _ _))

-- Weakening changes unary indices, so the full environment payload needs a
-- derived inflation. Literal levels and full node count themselves do not.
environment-fields : (Γ : Context.Telescope n) (i : Fin n)
  → (fst (Context.declarations Γ i) ≤ telescope-measure Γ) ×
    (L.Levels (telescope-measure Γ) (snd (Context.declarations Γ i)) ×
    (Full.size (snd (Context.declarations Γ i)) ≤ telescope-measure Γ))
environment-fields Context.empty ()
environment-fields (Context.extend Γ r D) i = S.fin-cases (λ i → (fst (Context.declarations (Context.extend Γ r D) i) ≤ telescope-measure (Context.extend Γ r D)) × (L.Levels (telescope-measure (Context.extend Γ r D)) (snd (Context.declarations (Context.extend Γ r D) i)) × (Full.size (snd (Context.declarations (Context.extend Γ r D) i)) ≤ telescope-measure (Context.extend Γ r D)))) i
  (telescope-rank Γ r D ,
    L.rename-levels fsuc D (L.levels-monotone D (telescope-declaration Γ r D) (levels-bounded D)) ,
    subst (_≤ telescope-measure (Context.extend Γ r D)) (sym (Full.rename-size fsuc D))
      (≤-trans (size-bounded D) (telescope-declaration Γ r D)))
  (λ j → ≤-trans (fst (environment-fields Γ j)) (telescope-parent Γ r D) ,
    L.rename-levels fsuc (snd (Context.declarations Γ j))
      (L.levels-monotone (snd (Context.declarations Γ j)) (telescope-parent Γ r D) (fst (snd (environment-fields Γ j)))) ,
    subst (_≤ telescope-measure (Context.extend Γ r D)) (sym (Full.rename-size fsuc (snd (Context.declarations Γ j))))
      (≤-trans (snd (snd (environment-fields Γ j))) (telescope-parent Γ r D)))

environment-budget : Nat → Nat
environment-budget g = Payload.node-bound g g · g

environment-bounded : (Γ : Context.Telescope n) → telescope-measure Γ ≤ g → (i : Fin n)
  → (fst (Context.declarations Γ i) ≤ g) × (measure (snd (Context.declarations Γ i)) ≤ environment-budget g)
environment-bounded {n = n} {g = g} Γ p i = ≤-trans (fst fields) p ,
  ≤-trans (Payload.size-bound code (L.levels-monotone code p (fst (snd fields))))
    (product-monotone (≤-k+ {k = 32 + 4 · g} (≤-trans (telescope-scope Γ) p))
      (≤-trans (snd (snd fields)) p))
  where
  fields = environment-fields Γ i
  code = snd (Context.declarations Γ i)
