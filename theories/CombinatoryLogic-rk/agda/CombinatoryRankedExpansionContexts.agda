{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRankedExpansionContexts where

-- Ranked proof-side contexts and ordinary context conversion for the
-- independent six-rule certificates. Declaration ranks remain explicit.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import CatalogueStages as St
import BoundedReduction as Raw
import CombinatoryExpansionTyping as E
import CombinatoryExpansionSubstitutions as Sub
import CombinatoryExpansionActions as Action
import CombinatoryIntrinsicCertificates as Old
import CombinatoryIntrinsicEquality as OldEq
private variable n m : Nat

data Context : Nat → Set where
  empty : Context zero
  extend : Context n → Nat → E.Shape n → Context (suc n)

erase : Context n → E.Context n
erase empty = E.empty
erase (extend Γ r A) = E.extend (erase Γ) A

data Good : Context n → Set where
  empty : Good empty
  extend : {Γ : Context n} {r : Nat} {A : E.Shape n}
    → Good Γ → E.Typing (erase Γ) A (Raw.U r) → Good (extend Γ r A)

data Equal : Context n → Context n → Set where
  empty : Equal empty empty
  extend : {Γ Δ : Context n} {r : Nat} {A B : E.Shape n}
    → Equal Γ Δ → E.Typing (erase Γ) A (Raw.U r) → E.Typing (erase Δ) B (Raw.U r)
    → E.Equal A B → Equal (extend Γ r A) (extend Δ r B)

wellformed : {Γ : Context n} → Good Γ → E.WellFormed (erase Γ)
wellformed empty = E.empty
wellformed (extend g p) = E.extend (wellformed g) p

GoodView : (Γ : Context n) → Set
GoodView empty = Unit
GoodView (extend Γ r A) = Good Γ × E.Typing (erase Γ) A (Raw.U r)
view-good : {Γ : Context n} → Good Γ → GoodView Γ
view-good empty = tt
view-good (extend g p) = g , p

left : {Γ Δ : Context n} → Equal Γ Δ → Good Γ
left empty = empty
left (extend e p q h) = extend (left e) p
right : {Γ Δ : Context n} → Equal Γ Δ → Good Δ
right empty = empty
right (extend e p q h) = extend (right e) q
reflexivity : {Γ : Context n} → Good Γ → Equal Γ Γ
reflexivity empty = empty
reflexivity (extend g p) = extend (reflexivity g) p p E.reflexivity
symmetry : {Γ Δ : Context n} → Equal Γ Δ → Equal Δ Γ
symmetry empty = empty
symmetry (extend e p q h) = extend (symmetry e) q p (E.symmetry h)

Map : E.Context n → E.Context n → Set
Map Γ Δ = (i : Fin _) → E.Typing Δ (Raw.var i) (E.lookup Γ i)

typed-identity : {Γ Δ : E.Context n} {t A : E.Shape n}
  → Map Γ Δ → E.Typing Γ t A → E.Typing Δ t A
typed-identity {Γ = Γ} {Δ} {t} {A} f h =
  transport (λ i → E.Typing Δ (Sub.replace-id t i) (Sub.replace-id A i))
    (Action.action (λ i → subst (E.Typing Δ (Raw.var i))
      (sym (Sub.replace-id (E.lookup Γ i))) (f i)) h)

lift-map : {Γ Δ : E.Context n} {A B : E.Shape n} {r : Nat}
  → Map Γ Δ → E.Typing Γ A (Raw.U r) → E.Equal A B
  → Map (E.extend Γ A) (E.extend Δ B)
lift-map {Γ = Γ} {Δ} {A} {B} f hA e i = St.fin-cases
  (λ i → E.Typing (E.extend Δ B) (Raw.var i) (E.lookup (E.extend Γ A) i)) i
  (E.conversion (E.free fzero) (Action.weakening (typed-identity f hA))
    (Action.equality-rename fsuc (E.symmetry e)))
  (λ j → Action.weakening (f j))

map : {Γ Δ : Context n} → Equal Γ Δ → Map (erase Γ) (erase Δ)
map empty ()
map (extend e p q h) = lift-map (map e) p h

typing : {Γ Δ : Context n} {t A : E.Shape n}
  → Equal Γ Δ → E.Typing (erase Γ) t A → E.Typing (erase Δ) t A
typing e = typed-identity (map e)

images-retract : (σ : E.Images n m) → Sub.images m (E.at σ) ≡ σ
images-retract E.nil = refl
images-retract (E.cons t σ) = cong (E.cons t) (images-retract σ)

domain : {Γ Δ : Context n} {Θ : E.Context m} {σ : E.Images n m}
  → Equal Γ Δ → E.Substitution (erase Γ) Θ σ → E.Substitution (erase Δ) Θ σ
domain e E.nil = E.nil
domain e (E.cons p q) = E.cons (domain e p) (typing e q)

codomain : {Γ : E.Context n} {Δ Θ : Context m} {σ : E.Images n m}
  → Equal Δ Θ → E.Substitution Γ (erase Δ) σ → E.Substitution Γ (erase Θ) σ
codomain {Γ = Γ} {Θ = Θ} {σ} e p =
  subst (E.Substitution Γ (erase Θ)) (images-retract σ)
    (Sub.certify (erase Θ) (E.at σ)
      (λ i → Action.action (Action.pointwise p) (map (symmetry e) i)))

old : Old.Context n → Context n
old Old.empty = empty
old (Old.extend Γ r D) = extend (old Γ) r (Old.expand D)
erase-old : (Γ : Old.Context n) → erase (old Γ) ≡ Old.context Γ
erase-old Old.empty = refl
erase-old (Old.extend Γ r D) = cong (λ Δ → E.extend Δ (Old.expand D)) (erase-old Γ)
old-good : {Γ : Old.Context n} → Old.Good Γ → Good (old Γ)
old-good Old.empty = empty
old-good (Old.extend {Γ = Γ} {r} {D} g d h) = extend (old-good g)
  (subst (λ Δ → E.Typing Δ (Old.expand D) (Raw.U r)) (sym (erase-old Γ)) h)
old-equal : {Γ Δ : Old.Context n} → OldEq.Context Γ Δ → Equal (old Γ) (old Δ)
old-equal OldEq.empty = empty
old-equal (OldEq.extend {Γ = Γ} {Δ} {r} {D} {F} e p q h) = extend (old-equal e)
  (subst (λ Θ → E.Typing Θ (Old.expand D) (Raw.U r)) (sym (erase-old Γ)) (Old.Form.sorted p))
  (subst (λ Θ → E.Typing Θ (Old.expand F) (Raw.U r)) (sym (erase-old Δ)) (Old.Form.sorted q)) h
