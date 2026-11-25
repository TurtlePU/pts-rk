{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedContextView where
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedDirectCertificates as C
import CombinatoryIntrinsicCertificates as Old
private variable n : Nat

Data : Nat → Set
Data zero = Unit
Data (suc n) = Σ (D.Context n) (λ _ → Σ Nat (λ _ → D.Type n))
view : D.Context n → Data n
view (D.Context.base Old.empty) = tt
view (D.Context.base (Old.extend Γ r A)) = D.Context.base Γ , r , D.Type.base A
view (D.Context.extend Γ r A) = Γ , r , A
canonical : {n : Nat} → Data n → D.Context n
canonical {zero} d = D.empty-context
canonical {suc n} (Γ , r , A) = D.Context.extend Γ r A
meaning : (Γ : D.Context n) → C.context (canonical (view Γ)) ≡ C.context Γ
meaning (D.Context.base Old.empty) = refl
meaning (D.Context.base (Old.extend Γ r A)) = refl
meaning (D.Context.extend Γ r A) = refl
parent : D.Context (suc n) → D.Context n
parent Γ = fst (view Γ)
rank : D.Context (suc n) → Nat
rank Γ = fst (snd (view Γ))
type : D.Context (suc n) → D.Type n
type Γ = snd (snd (view Γ))
