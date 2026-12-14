{-# OPTIONS --cubical --safe --guardedness #-}
module NominalOriginalReadout where

-- Relevant ORIGINAL typing/computation witnesses for the existing nominal
-- native carriers. Checking/normalization here reconstructs proof witnesses;
-- it is never used by the pure combinatory encoder or its executor.
open import PTSPrelude
open import FiniteSyntax using (fzero)
open import NominalStructure using (body; code)
open import NominalModel using (Model)
import NominalModel as Model
import NominalStructure as Structure
import NominalModelCodes as Codes
import NominalModelApplication as Application
import NominalFamilyReadout as Family
import NominalOperations as N
import NormalizedNaturalModel as M
import NormalizedInference as I
import NormalizedFamilies as F
import NormalizedCanonicalWitnesses as Witness
import NativeTyping as Native
import NativeBidirectional as Check
import NativeRankCoverage as Coverage
import NativeNormalization as Normalize
import NativeConfluence as Confluence
import NativeInversion as Inversion
import NativeSubstitution as Sub
import NativeCertificates as Certificates
import BoundedReduction as Raw
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Relation.Nullary using (Discrete→isSet)

recover-typing : ∀ {n} {Γ : Native.Context n} (wf : Native.WellFormed Γ) (t A : Native.Term n)
  → ∥ Native.Typ Γ t A ∥₁ → Native.Typ Γ t A
recover-typing wf t A = Witness.choose (Check.check wf t A)

recover-beta : ∀ {n} {Γ : Native.Context n} {t A u : Native.Term n}
  → Native.WellFormed Γ → Native.Typ Γ t A → Raw.Normal u → ∥ Native.Beta t u ∥₁ → Native.Beta t u
recover-beta {u = u} wf typed normal agreement = Native.beta-trans
  (Confluence.steps-beta (Normalize.nf-reduces normalized)) (Inversion.beta-path equal)
  where
  normalized = Coverage.normalize-typed wf typed
  equal : Normalize.nf normalized ≡ u
  equal = PT.rec (Discrete→isSet Certificates.term-discrete _ _)
    (λ e → Confluence.normal-beta-unique (Normalize.nf-normal normalized) normal
      (Native.beta-trans (Native.beta-sym (Confluence.steps-beta (Normalize.nf-reduces normalized))) e)) agreement

typed : {Γ : N.Con} (t : N.Tm Γ)
  → Native.Typ (M.context (N.rawCon Γ)) (body t) (code (snd (N.tyOf t)))
typed {Γ} t = recover-typing (M.wellformed (N.rawCon Γ)) (body t) (code (snd (N.tyOf t)))
  (I.has-type (M.wellformed (N.rawCon Γ)) (N.rawTm t))

sorted : {Γ : N.Con} {r : Nat} (A : N.Ty Γ r)
  → Native.Typ (M.context (N.rawCon Γ)) (code A) (Raw.U r)
sorted {Γ} {r} A = recover-typing (M.wellformed (N.rawCon Γ)) (code A) (Raw.U r) (F.typed (N.rawTy A))

at : {Γ : N.Con} {r : Nat} (t : N.Tm Γ) (A : N.Ty Γ r)
  → N.tyOf t ≡ (r , A) → Native.Typ (M.context (N.rawCon Γ)) (body t) (code A)
at t A p = subst (Native.Typ _ (body t)) (cong (λ T → code (snd T)) p) (typed t)

module FromModel (model : Model)
  (native-type : {Γ : N.Con} (t : N.Tm Γ) → Model.Model.tyOf model t ≡ N.tyOf t)
  (codes : Codes.CodeLaws model) (op : Application.Application model) where
  private
    module Op = Structure.Structure model
    module Laws = Codes.CodeLaws codes
    module App = Application.Application op

  guarded : {Γ : N.Con} {r : Nat} (t : N.Tm Γ) (A : N.Ty Γ r)
    → Op.tyOf t ≡ (r , A) → Native.Typ (M.context (N.rawCon Γ)) (body t) (code A)
  guarded t A p = at t A (sym (native-type t) ∙ p)

  module FamilyTyping (Γ : N.Con) (a b : Nat) (D E : N.Tm Γ)
    (pD : Op.tyOf D ≡ (zero , Op.universe a))
    (pE : Op.tyOf E ≡ (suc a , Op.Pi (Op.El a D pD) (Op.universe b))) where
    module View = Family.Family model codes op Γ a b D E pD pE
    private ctx = M.context (N.rawCon Γ)
    domain : Native.Typ ctx (body D) (Raw.U a)
    domain = subst (Native.Typ ctx (body D)) (Laws.universe-code a) (guarded D (Op.universe a) pD)
    family : Native.Typ ctx (body E) (Raw.pi (body D) (Raw.U b))
    family = subst (Native.Typ ctx (body E)) View.universe-family-code
      (guarded E (Op.Pi View.domain (Op.universe b)) pE)
    opened : Native.Typ (Native.extend ctx (body D)) (Raw.app (Raw.shift (body E)) (Raw.var fzero)) (Raw.U b)
    opened = Native.application (Sub.weakening family) (Native.lookup-var fzero)

    module Apply (f x : N.Tm Γ)
      (pf : Op.tyOf f ≡ (max (suc a) b , Op.Pi View.domain View.family))
      (px : Op.tyOf x ≡ (a , View.domain)) where
      argument : Native.Typ ctx (body x) (body D)
      argument = subst (Native.Typ ctx (body x)) View.domain-code (guarded x View.domain px)
      function : Native.Typ ctx (body f) (Raw.pi (body D) (Raw.app (Raw.shift (body E)) (Raw.var fzero)))
      function = recover-typing (M.wellformed (N.rawCon Γ)) _ _
        (PT.map (λ e → Native.conversion (guarded f (Op.Pi View.domain View.family) pf)
          (Native.product domain opened) (Native.beta-sym e)) View.product-sound)
      private
        px′ = px ∙ λ i → a , sym (Op.ty-id View.domain) i
      value : N.Tm Γ
      value = App.apply View.domain View.family f x pf px′
      computes : Native.Beta (Raw.app (body f) (body x)) (body value)
      computes = recover-beta (M.wellformed (N.rawCon Γ)) (Native.application function argument)
        (I.body-normal (N.rawTm value)) (App.apply-sound View.domain View.family f x pf px′)

import NativeNominalModel as NativeModel
import NativeNominalCodes as NativeCodes
import NativeNominalApplication as NativeApplication

-- An actual original-native instance, with no preservation assumption.
module Original = FromModel NativeModel.native (λ t → refl) NativeCodes.native NativeApplication.native
