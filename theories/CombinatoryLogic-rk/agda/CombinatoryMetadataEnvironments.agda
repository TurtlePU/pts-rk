{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataEnvironments where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Nat.Order using (_≤_)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryAnnotatedOpening as O
import CombinatoryHereditary as H
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalMetadataRenaming as Rename
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataTypingRenaming as MetaRename
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalRenaming as OldRename
import CombinatoryHereditaryEnvironments as Old
import NativeTyping as Native
import NativeSubstitution as Sub
import NativePreservation as Preservation
import NativeRanks as Rank
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

Environment : C.Context n → (Fin m → T.Code n) → Set
Environment Δ σ = ∀ i → Canon.Canonical Δ (σ i)

values : {Δ : C.Context n} {σ : Fin m → T.Code n} → Environment Δ σ → Fin m → Native.Term n
values env i = Meta.read (env i)

Proper : (Γ : Native.Context n) {Δ : C.Context n} {σ : Fin m → T.Code n} → Environment Δ σ → Set
Proper Γ env = ∀ i → Meta.Proper Γ (env i)

Bounded : (Γ : Native.Context n) → Nat → {Δ : C.Context n} {σ : Fin m → T.Code n} → Environment Δ σ → Set
Bounded Γ r env = Old.Bounded Γ r (λ i → Canon.normal (env i))

lift : (Δ : C.Context n) (a : Nat) (D : T.Code n) {σ : Fin m → T.Code n}
  → Environment Δ σ → Environment (Atom.extend Δ a D) (H.lift σ)
lift Δ a D env i = St.fin-cases (λ i → Canon.Canonical (Atom.extend Δ a D) (H.lift _ i)) i
  (Canon.neutral (Canon.free fzero)) (λ j → Rename.weaken Δ a D (env j))

lift-values : (Δ : C.Context n) (a : Nat) (D : T.Code n) {σ : Fin m → T.Code n}
  (env : Environment Δ σ) → values (lift Δ a D env) ≡ Raw.liftSubstitution (values env)
lift-values Δ a D env = funExt (λ i → St.fin-cases
  (λ i → values (lift Δ a D env) i ≡ Raw.liftSubstitution (values env) i) i refl
  (λ j → Rename.weaken-readback Δ a D (env j)))

lift-proper : {Γ : Native.Context n} (Δ : C.Context n) (a : Nat) (D : T.Code n) (V : Native.Term n)
  {σ : Fin m → T.Code n} (env : Environment Δ σ)
  → Proper Γ env → Proper (Native.extend Γ V) (lift Δ a D env)
lift-proper {Γ = Γ} Δ a D V env h i = St.fin-cases
  (λ i → Meta.Proper (Native.extend Γ V) (lift Δ a D env i)) i tt
  (λ j → MetaRename.weaken Δ a D V (env j) (h j))

lift-bound : {r : Nat} {Γ : Native.Context n} (Δ : C.Context n) (a : Nat)
  (D : T.Code n) (V : Native.Term n) {σ : Fin m → T.Code n} (env : Environment Δ σ)
  → Bounded Γ r env → Bounded (Native.extend Γ V) r (lift Δ a D env)
lift-bound {r = r} {Γ = Γ} Δ a D V env h i = St.fin-cases
  (λ i → Old.ValueBound (Native.extend Γ V) r (Canon.normal (lift Δ a D env i))) i
  (inl (N.free fzero)) shifted
  where
  shifted : ∀ j → Old.ValueBound (Native.extend Γ V) r (Canon.normal (Rename.weaken Δ a D (env j)))
  shifted j with h j
  ... | inl p = inl (OldRename.neutral OldRename.weakening p)
  ... | inr (q , le , hq) = inr (q , le ,
    subst (λ t → Rank.TypeRank (Native.extend Γ V) t q) (sym (Rename.weaken-readback Δ a D (env j)))
      (Rank.type-rank-rename Sub.typed-ren-shift hq))

lift-typed : {Γ : Native.Context m} {Γ′ : Native.Context n}
  (Δ : C.Context n) (a : Nat) (D : T.Code n) (A : Native.Term m) (A′ : Native.Term n)
  {σ : Fin m → T.Code n} (env : Environment Δ σ)
  → Sub.TypedSub Γ Γ′ (values env)
  → Native.Typ Γ′ (Raw.replace (values env) A) (Raw.U a)
  → Native.Beta (Raw.replace (values env) A) A′
  → Sub.TypedSub (Native.extend Γ A) (Native.extend Γ′ A′) (values (lift Δ a D env))
lift-typed {Γ = Γ} {Γ′} Δ a D A A′ env hσ hA eq = subst
  (Sub.TypedSub (Native.extend Γ A) (Native.extend Γ′ A′)) (sym (lift-values Δ a D env))
  (λ i → Preservation.context-last-change hA eq (Sub.typed-lift {Γ = Γ} {Δ = Γ′} hσ A i))

single : (Δ : C.Context n) {x : T.Code n} → Canon.Canonical Δ x → Environment Δ (O.single x)
single Δ {x} nx i = St.fin-cases (λ i → Canon.Canonical Δ (O.single x i)) i nx (λ j → Canon.neutral (Canon.free j))

single-values : (Δ : C.Context n) {x : T.Code n} (nx : Canon.Canonical Δ x)
  → values (single Δ nx) ≡ Raw.single (Meta.read nx)
single-values Δ nx = funExt (λ i → St.fin-cases
  (λ i → values (single Δ nx) i ≡ Raw.single (Meta.read nx) i) i refl (λ _ → refl))

single-proper : {Γ : Native.Context n} (Δ : C.Context n) {x : T.Code n} (nx : Canon.Canonical Δ x)
  → Meta.Proper Γ nx → Proper Γ (single Δ nx)
single-proper {Γ = Γ} Δ nx hx i = St.fin-cases (λ i → Meta.Proper Γ (single Δ nx i)) i hx (λ _ → tt)

single-bound : {r : Nat} {Γ : Native.Context n} (Δ : C.Context n) {x : T.Code n}
  (nx : Canon.Canonical Δ x) (q : Nat) → q ≤ r → Rank.TypeRank Γ (Meta.read nx) q
  → Bounded Γ r (single Δ nx)
single-bound {r = r} {Γ = Γ} Δ nx q le hq i = St.fin-cases
  (λ i → Old.ValueBound Γ r (Canon.normal (single Δ nx i))) i (inr (q , le , hq)) (λ j → inl (N.free j))

single-typed : {Γ : Native.Context n} (Δ : C.Context n) {x : T.Code n} (nx : Canon.Canonical Δ x)
  {A : Native.Term n} → Native.Typ Γ (Meta.read nx) A
  → Sub.TypedSub (Native.extend Γ A) Γ (values (single Δ nx))
single-typed {Γ = Γ} Δ nx {A} hx = subst (Sub.TypedSub (Native.extend Γ A) Γ)
  (sym (single-values Δ nx)) (Sub.single-typed hx)

bounded-monotone : {r s : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  {σ : Fin m → T.Code n} (env : Environment Δ σ)
  → r ≤ s → Bounded Γ r env → Bounded Γ s env
bounded-monotone env le = Old.bounded-monotone {env = λ i → Canon.normal (env i)} le
