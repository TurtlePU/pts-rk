{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedNativeQuotation where

-- Original annotated terms enter the same public inferred-value interface
-- as the direct binder-free evaluator. Beta completeness compares the WHOLE
-- value, including the inferred type and rank, independently of witnesses.
open import PTSPrelude
open import CombinatoryCheckedNormal using (Con; Tm; native; scope)
import CombinatoryCheckedValues as Values
import CombinatoryNormalInferredEvidence as Evidence
import CombinatoryNativeQuotation as Q
import CombinatoryNativeQuotationLaws as Laws
import CombinatoryNativeContextQuotation as Context
import NativeTyping as Native
private variable n : Nat

pack : (Γ : Con n) {t : Native.Term n} → Q.Quoted (native Γ) (scope Γ) t → Values.Value Γ
pack Γ q = Values.from-value Γ (Q.Quoted.value q)

complete : (Γ : Con n) {t u : Native.Term n}
  (q : Q.Quoted (native Γ) (scope Γ) t) (r : Q.Quoted (native Γ) (scope Γ) u)
  → Native.Beta t u → pack Γ q ≡ pack Γ r
complete Γ q r eq = Values.congruence Γ (Laws.complete q r eq)
  (Evidence.from-value (Q.Quoted.value q)) (Evidence.from-value (Q.Quoted.value r))

reflect : (Γ : Con n) {t u : Native.Term n}
  (q : Q.Quoted (native Γ) (scope Γ) t) (r : Q.Quoted (native Γ) (scope Γ) u)
  → pack Γ q ≡ pack Γ r → Native.Beta t u
reflect Γ q r eq = Laws.reflect q r (cong (λ v → Tm.code (Values.Value.term v)) eq)

module Original {n : Nat} {Γ : Native.Context n} (wf : Native.WellFormed Γ) where
  module O = Context.Original wf
  normal-context = O.normal-context

  reify : (t : Native.Term n) {A : Native.Term n} → Native.Typ Γ t A → Values.Value normal-context
  reify t h = pack normal-context (O.reify t h)

  beta-complete : {t u A B : Native.Term n} (ht : Native.Typ Γ t A) (hu : Native.Typ Γ u B)
    → Native.Beta t u → reify t ht ≡ reify u hu
  beta-complete {t} {u} ht hu = complete normal-context (O.reify t ht) (O.reify u hu)

  beta-reflect : {t u A B : Native.Term n} (ht : Native.Typ Γ t A) (hu : Native.Typ Γ u B)
    → reify t ht ≡ reify u hu → Native.Beta t u
  beta-reflect {t} {u} ht hu = reflect normal-context (O.reify t ht) (O.reify u hu)
