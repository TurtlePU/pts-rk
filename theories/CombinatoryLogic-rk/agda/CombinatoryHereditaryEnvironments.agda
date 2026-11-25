{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHereditaryEnvironments where

-- Canonical substitutions and the proof-side rank budget for their values.
-- Fresh neutral variables carry no rank restriction; only values capable of
-- creating a function redex need a bound. All typing uses original Native.Typ.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Nat.Order using (_≤_)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedOpening as O
import CombinatoryHereditary as H
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalRenaming as Rename
import CombinatoryCanonicalReadback as Read
import BoundedReduction as Raw
import NativeTyping as Native
import NativeSubstitution as Sub
import NativeRanks as Rank
private module T = A.Syntax A.CatalogueAtom
private variable m n r : Nat

Environment : (Fin m → T.Code n) → Set
Environment σ = ∀ i → N.Normal (σ i)

values : {σ : Fin m → T.Code n} → Environment σ → Fin m → Native.Term n
values env i = Read.read (env i)

lift : {σ : Fin m → T.Code n} → Environment σ → Environment (H.lift σ)
lift {σ = σ} env i = St.fin-cases (λ i → N.Normal (H.lift σ i)) i
  (N.neutral (N.free fzero)) (λ j → Rename.weaken (env j))

single : {x : T.Code n} → N.Normal x → Environment (O.single x)
single {x = x} nx i = St.fin-cases (λ i → N.Normal (O.single x i)) i nx (λ j → N.neutral (N.free j))

lift-values : {σ : Fin m → T.Code n} (env : Environment σ) (i : Fin (suc m))
  → values (lift env) i ≡ Raw.liftSubstitution (values env) i
lift-values env i = St.fin-cases
  (λ i → values (lift env) i ≡ Raw.liftSubstitution (values env) i) i refl
  (λ j → Read.weakening (env j))

single-values : {x : T.Code n} (nx : N.Normal x) (i : Fin (suc n))
  → values (single nx) i ≡ Raw.single (Read.read nx) i
single-values nx i = St.fin-cases
  (λ i → values (single nx) i ≡ Raw.single (Read.read nx) i) i refl (λ _ → refl)

ValueBound : (Γ : Native.Context n) → Nat → {t : T.Code n} → N.Normal t → Set
ValueBound Γ r {t} nt = N.Neutral t ⊎ Σ Nat (λ q → (q ≤ r) × Rank.TypeRank Γ (Read.read nt) q)

Bounded : (Γ : Native.Context n) → Nat → {σ : Fin m → T.Code n} → Environment σ → Set
Bounded Γ r env = ∀ i → ValueBound Γ r (env i)

weaken-bound : {Γ : Native.Context n} {A : Native.Term n} {t : T.Code n} {nt : N.Normal t}
  → ValueBound Γ r nt → ValueBound (Native.extend Γ A) r (Rename.weaken nt)
weaken-bound (inl p) = inl (Rename.neutral Rename.weakening p)
weaken-bound {Γ = Γ} {A} {nt = nt} (inr (q , le , hq)) = inr (q , le ,
  subst (λ t → Rank.TypeRank (Native.extend Γ A) t q) (sym (Read.weakening nt))
    (Rank.type-rank-rename Sub.typed-ren-shift hq))

lift-bound : {r : Nat} {Γ : Native.Context n} (A : Native.Term n) {σ : Fin m → T.Code n}
  (env : Environment σ) → Bounded Γ r env → Bounded (Native.extend Γ A) r (lift env)
lift-bound {r = r} {Γ = Γ} A env bounds i = St.fin-cases
  (λ i → ValueBound (Native.extend Γ A) r (lift env i)) i
  (inl (N.free fzero)) (λ j → weaken-bound {Γ = Γ} {A = A} {nt = env j} (bounds j))

single-bound : {r : Nat} {Γ : Native.Context n} {x : T.Code n} (nx : N.Normal x) (q : Nat)
  → q ≤ r → Rank.TypeRank Γ (Read.read nx) q → Bounded Γ r (single nx)
single-bound {r = r} {Γ = Γ} nx q le hq i = St.fin-cases
  (λ i → ValueBound Γ r (single nx i)) i (inr (q , le , hq)) (λ j → inl (N.free j))

open import Cubical.Data.Nat.Order using (≤-trans)

bound-monotone : {r s : Nat} {Γ : Native.Context n} {t : T.Code n} {nt : N.Normal t}
  → r ≤ s → ValueBound Γ r nt → ValueBound Γ s nt
bound-monotone le (inl p) = inl p
bound-monotone le (inr (q , p , hq)) = inr (q , ≤-trans p le , hq)

bounded-monotone : {r s : Nat} {Γ : Native.Context n} {σ : Fin m → T.Code n}
  {env : Environment σ} → r ≤ s → Bounded Γ r env → Bounded Γ s env
bounded-monotone {env = env} le bounds i = bound-monotone {nt = env i} le (bounds i)
