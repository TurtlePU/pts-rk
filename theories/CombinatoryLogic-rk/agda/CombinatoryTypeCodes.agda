{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTypeCodes where

-- Source-side type quotation certificates and proved constructors. There is
-- no general quotation assumption: the arbitrary Pi/abstraction step is open.
open import PTSPrelude
open import StrongCombinatory
open import CombinatoryLogical using (applyP; applyP-beta; productFamily; El-cong)

private
  variable
    Γ Δ : Con
    a b r : Nat

record TypeCode (A : Ty Γ r) : Set where
  constructor encoded
  field
    term : Tm Γ
    typed : tyOf term ≡ (zero , U r)
    decodes : El r term typed ≡ A
open TypeCode public

universe-code : (i : Nat) → TypeCode (U {Γ = Γ} i)
universe-code i = encoded (univ i) (univType i) (El-univ i)

decoded-code : (t : Tm Γ) (p : tyOf t ≡ (zero , U r)) → TypeCode (El r t p)
decoded-code t p = encoded t p refl

transport-code : {A B : Ty Γ r} → A ≡ B → TypeCode A → TypeCode B
transport-code p (encoded t ht e) = encoded t ht (e ∙ p)

substitute-code : {A : Ty Δ r} → TypeCode A → (σ : Sub Γ Δ)
  → TypeCode (subTy A σ)
substitute-code {r = r} (encoded t ht e) σ = encoded (subTm t σ) ht′
  (sym (El-sub r t ht σ ht′) ∙ cong (λ A → subTy A σ) e)
  where
  ht′ : tyOf (subTm t σ) ≡ (zero , U r)
  ht′ = cong (λ X → subRanked X σ) ht ∙ λ i → zero , U-sub r σ i

-- The family input is an ordinary source function, not a premise asserting
-- that an arbitrary wanted body has already been bracket-compiled. This
-- constructor covers dependent families presented as application of f to x.
product-code : (A : TmAt Γ (U a))
  (f : TmAt Γ (Pi (El a (fst A) (snd A)) (U b)))
  → TypeCode (Pi (El a (fst A) (snd A)) (productFamily a b A f))
product-code {a = a} {b = b} A f =
  encoded (fst (applyP a b A f)) (snd (applyP a b A f)) (applyP-beta a b A f)

-- Quotation respects an arbitrary source equality of the decoded type;
-- this includes the source quotient paths without pattern-matching on them.
quote-converts : {A B : Ty Γ r} → TypeCode A → A ≡ B → TypeCode B
quote-converts q p = transport-code p q
