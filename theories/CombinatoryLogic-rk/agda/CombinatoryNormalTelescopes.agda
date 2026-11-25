{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalTelescopes where

-- Intrinsically typed finite telescope templates. These are instantiated only
-- by the fixed catalogue; folding/exposure builds binder-free code via the
-- normal constructors. No native-term quotation or native evaluator is used.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import NativeTyping as Native
private variable n k r : Nat

data Telescope (Γ : Native.Context n) (Δ : C.Context n) : ∀ {k} → St.Ranks k → Nat → Set where
  end : N.Type Γ Δ r → Telescope Γ Δ St.[] r
  bind : ∀ {k a r} {rs : St.Ranks k} (D : N.Type Γ Δ a)
    → Telescope (N.native-extension D) (N.code-extension D) rs r → Telescope Γ Δ (a St.∷ rs) r

fold : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  → Telescope Γ Δ rs r → N.Type Γ Δ (St.product-rank rs r)
fold (end D) = D
fold (bind D ts) = N.product D (fold ts)

exposed : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  → Telescope Γ Δ rs r → Fin (suc k) → V.Value Γ Δ
exposed (end D) e = V.pack (N.as-term D)
exposed {rs = a St.∷ rs} (bind D ts) e = St.fin-cases (λ _ → V.Value _ _) e
  (V.pack (N.as-term (fold (bind {a = a} D ts)))) (λ q → V.function D (exposed ts q))

exposed-rank : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  (ts : Telescope Γ Δ rs r) (e : Fin (suc k)) → V.Value.rank (exposed ts e) ≡ St.prefix-rank rs e
exposed-rank (end D) e = St.fin-cases (λ e → V.Value.rank (exposed (end D) e) ≡ St.prefix-rank St.[] e) e refl (λ ())
exposed-rank {rs = a St.∷ rs} (bind D ts) e = St.fin-cases
  (λ e → V.Value.rank (exposed (bind {a = a} D ts) e) ≡ St.prefix-rank (a St.∷ rs) e) e refl
  (λ q → cong (max (suc a)) (exposed-rank ts q))

cut : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  → Telescope Γ Δ rs r → (j : Fin (suc k)) → Nat → Telescope Γ Δ (St.take-ranks rs j) zero
cut (end D) j d = St.fin-cases (λ j → Telescope _ _ (St.take-ranks St.[] j) zero) j (end (N.universe d)) (λ ())
cut {rs = a St.∷ rs} (bind D ts) j d = St.fin-cases
  (λ j → Telescope _ _ (St.take-ranks (a St.∷ rs) j) zero) j
  (end (N.universe d)) (λ q → bind D (cut ts q d))

domain : {Γ : Native.Context n} {Δ : C.Context n} {rs : St.Ranks k}
  → Telescope Γ Δ rs r → (j : Fin k)
  → Telescope Γ Δ (St.domain-prefix-ranks rs j) (St.domain-rank rs j)
domain (end D) ()
domain {rs = a St.∷ rs} (bind D ts) j = St.fin-cases
  (λ j → Telescope _ _ (St.domain-prefix-ranks (a St.∷ rs) j) (St.domain-rank (a St.∷ rs) j)) j
  (end D) (λ q → bind D (domain ts q))
