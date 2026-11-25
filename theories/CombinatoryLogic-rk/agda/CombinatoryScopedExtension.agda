{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryScopedExtension where

-- The contextual readout's extension equation follows from its actual
-- context recursion and ordinary decoder computation. It is not an extra
-- representation or typing assumption.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl)
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryScopedReadout as Scoped
import NominalOperations as N
import NominalStructure as Nominal
import NormalizedNaturalModel as Model
import NativeTyping as Native
private module S = Annotated.CatalogueSource

cast-extension : {m n : Nat} (p : m ≡ n)
  (Γ : Native.Context m) (A : Native.Term m)
  → subst Native.Context (cong suc p) (Native.extend Γ A)
    ≡ Native.extend (subst Native.Context p Γ) (subst Native.Term p A)
cast-extension {m} p Γ A = J
  (λ n p → subst Native.Context (cong suc p) (Native.extend Γ A)
    ≡ Native.extend (subst Native.Context p Γ) (subst Native.Term p A))
  (substRefl {B = Native.Context} (Native.extend Γ A)
    ∙ cong₂ Native.extend (sym (substRefl {B = Native.Context} Γ))
      (sym (substRefl {B = Native.Term} A))) p

module Point
  (Graph : C.Con → N.Con → Set)
  (interpret-type : ∀ {Γ r} (γ : N.Con) → Graph Γ γ → C.Ty Γ r → N.Ty γ r)
  (interpret-term : ∀ {Γ} (γ : N.Con) → Graph Γ γ → C.Tm Γ → N.Tm γ)
  (empty-graph : Graph C.empty N.ε)
  (extend-graph : ∀ {Γ r} (γ : N.Con) (w : Graph Γ γ) (A : C.Ty Γ r)
    → Graph (C.ext Γ A) (N.ext γ (interpret-type γ w A)))
  (decoded : ∀ {Γ} (γ : N.Con) (w : Graph Γ γ) (r : Nat)
    (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U r))
    → Nominal.code (interpret-type γ w (C.El r t p))
      ≡ Nominal.body (interpret-term γ w t)) where

  module Scope = Scoped.Contexts Graph interpret-type empty-graph extend-graph

  subject : ∀ {n} (Ω : S.Context n) → C.Tm (S.world Ω) → Native.Term n
  subject Ω t = subst Native.Term (Scope.scope Ω)
    (Nominal.body (interpret-term (fst (Scope.environment Ω)) (snd (Scope.environment Ω)) t))

  context-extension : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n)
    (v : C.Tm (S.world Ω)) (represented : S.Realizes Ω D v)
    (sorted : C.tyOf v ≡ (zero , C.U r))
    → Scope.context (S.extend Ω r D v represented sorted)
      ≡ Native.extend (Scope.context Ω) (subject Ω v)
  context-extension Ω r D v represented sorted =
    cast-extension (Scope.scope Ω)
      (Model.context (N.rawCon (fst (Scope.environment Ω))))
      (Nominal.code (interpret-type (fst (Scope.environment Ω)) (snd (Scope.environment Ω)) (C.El r v sorted)))
    ∙ cong (Native.extend (Scope.context Ω))
      (cong (subst Native.Term (Scope.scope Ω))
        (decoded (fst (Scope.environment Ω)) (snd (Scope.environment Ω)) r v sorted))
