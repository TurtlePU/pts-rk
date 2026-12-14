{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalRenaming where

-- Fresh-variable opening/weakening preserves the precise annotated invariant.
-- A finite injection carries a computable partial inverse, so every compiler
-- declaration environment is reconstructed from source data without a choice
-- operation or an assumed context quotation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryPureRenaming as R
import CombinatoryCanonicalInputs as N
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

record Embedding (m n : Nat) : Set where
  field
    forward : Fin m → Fin n
    backward : Fin n → Maybe (Fin m)
    section : ∀ i → backward (forward i) ≡ just i
open Embedding

empty : Embedding zero n
empty = record { forward = λ () ; backward = λ _ → nothing ; section = λ () }

weakening : Embedding n (suc n)
weakening = record
  { forward = fsuc
  ; backward = λ i → St.fin-cases (λ _ → Maybe (Fin _)) i nothing just
  ; section = λ _ → refl
  }

lift : Embedding m n → Embedding (suc m) (suc n)
lift e = record
  { forward = R.lift (forward e)
  ; backward = λ i → St.fin-cases (λ _ → Maybe (Fin _)) i (just fzero)
      (λ j → St.map-maybe fsuc (backward e j))
  ; section = λ i → St.fin-cases
      (λ i → St.fin-cases (λ _ → Maybe (Fin _)) (R.lift (forward e) i) (just fzero)
        (λ j → St.map-maybe fsuc (backward e j)) ≡ just i) i refl
      (λ j → cong (St.map-maybe fsuc) (section e j))
  }

private
  entry : (e : Embedding m n) → C.Context m → Maybe (Fin m) → Σ Nat (λ _ → T.Code n)
  entry e Γ nothing = zero , T.universe zero
  entry e Γ (just i) = fst (Γ i) , T.rename (forward e) (snd (Γ i))

context : Embedding m n → C.Context m → C.Context n
context e Γ j = entry e Γ (backward e j)

context-square : (e : Embedding m n) (Γ : C.Context m) (i : Fin m)
  → context e Γ (forward e i) ≡ (fst (Γ i) , T.rename (forward e) (snd (Γ i)))
context-square e Γ i = cong (entry e Γ) (section e i)

mutual
  normal : (e : Embedding m n) {t : T.Code m} → N.Normal t → N.Normal (T.rename (forward e) t)
  normal e (N.universe i) = N.universe i
  normal e (N.neutral p) = N.neutral (neutral e p)
  normal e (N.function Γ a D body nD nb) = subst N.Normal
    (sym (R.compile A.classifier-program Γ (context e Γ) (forward e) (context-square e Γ) a D body))
    (N.function (context e Γ) a (T.rename (forward e) D) (T.rename (R.lift (forward e)) body)
      (normal e nD) (normal (lift e) nb))
  normal e (N.product Γ a b D body nD nb) = subst N.Normal
    (sym (R.product Γ (context e Γ) (forward e) (context-square e Γ) a b D body))
    (N.product (context e Γ) a b (T.rename (forward e) D) (T.rename (R.lift (forward e)) body)
      (normal e nD) (normal (lift e) nb))

  neutral : (e : Embedding m n) {t : T.Code m} → N.Neutral t → N.Neutral (T.rename (forward e) t)
  neutral e (N.free i) = N.free (forward e i)
  neutral e (N.application nf nx) = N.application (neutral e nf) (normal e nx)

weaken : {t : T.Code n} → N.Normal t → N.Normal (T.rename fsuc t)
weaken = normal weakening

closed : {t : T.Code zero} → N.Normal t → N.Normal {n} (T.rename (λ ()) t)
closed = normal empty
