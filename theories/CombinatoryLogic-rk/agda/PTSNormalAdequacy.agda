{-# OPTIONS --cubical --safe --guardedness #-}
module PTSNormalAdequacy where

-- The original annotated judgment is the adequacy target. This module is
-- proof-side readback/quotation; PTSNormal.normalize remains the independent
-- direct binder-free executor. No reverse reduction typing is used.
open import PTSPrelude
open import Cubical.Relation.Nullary using (Dec; mapDec)
open import PTSNormal
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedEquivalence as E
import CombinatoryCheckedNormal as Checked
import CombinatoryCheckedConversion as Read
import CombinatoryCheckedNativeQuotation as Quotation
import CombinatoryCheckedNativeRetraction as Retraction
import CombinatoryCheckedEvaluationAgreement as Agreement
import CombinatoryCheckedValueEquality as Equality
import CombinatoryCheckedTraversal as Direct
import CombinatoryCheckedTraversalSoundness as DirectSound
import CombinatoryNormalAlgebra as Backend
import CombinatoryNativeAnnotations as Annotations
import CombinatoryAnnotatedCode as Annotated
import NativeTyping as Native
import BoundedReduction as Raw
private module Code = Annotated.Syntax Annotated.CatalogueAtom
private variable Γ : Con
private variable r n : Nat

native : (Γ : Con) → Native.Context (length Γ)
native Γ = Checked.native (E.context (snd Γ))
wellformed : (Γ : Con) → Native.WellFormed (native Γ)
wellformed Γ = Checked.wellformed (E.context (snd Γ))

read-type : Ty Γ r → Native.Term (length Γ)
read-type A = Read.read-type (E.type A)
read : Tm Γ → Native.Term (length Γ)
read t = Retraction.read (E.value t)
sorted : (A : Ty Γ r) → Native.Typ (native Γ) (read-type A) (Raw.U r)
sorted A = Backend.TypeEvidence.sorted (Checked.type-evidence (E.type A))
typed : (t : Tm Γ) → Native.Typ (native Γ) (read t) (read-type (snd (tyOf t)))
typed t = Retraction.typed (E.value t)

beta-complete : (Γ : Con) (t u : Tm Γ) → Native.Beta (read t) (read u) → t ≡ u
beta-complete Γ t u eq = cong E.from-value (Equality.beta-complete (E.context (snd Γ)) (E.value t) (E.value u) eq)
beta-reflect : {t u : Tm Γ} → t ≡ u → Native.Beta (read t) (read u)
beta-reflect eq = Equality.beta-reflect (cong E.value eq)
subject-injective : (Γ : Con) (t u : Tm Γ)
  → G.Tm.code (G.Value.term t) ≡ G.Tm.code (G.Value.term u) → t ≡ u
subject-injective Γ t u eq = cong E.from-value (Equality.subject-injective (E.context (snd Γ)) (E.value t) (E.value u) eq)
equal? : (Γ : Con) (t u : Tm Γ) → Dec (t ≡ u)
equal? Γ t u = mapDec (cong E.from-value) (λ p e → p (cong E.value e))
  (Equality.equal? (E.context (snd Γ)) (E.value t) (E.value u))

reify : (Γ : Con) (t : Native.Term (length Γ)) {A : Native.Term (length Γ)}
  → Native.Typ (native Γ) t A → Tm Γ
reify Γ t h = E.from-value (Retraction.normalize (E.context (snd Γ)) t h)
reify-sound : (Γ : Con) (t : Native.Term (length Γ)) {A : Native.Term (length Γ)}
  (h : Native.Typ (native Γ) t A) → Raw.Steps t (read (reify Γ t h))
reify-sound Γ = Retraction.sound (E.context (snd Γ))
retraction : (Γ : Con) (t : Tm Γ) → reify Γ (read t) (typed t) ≡ t
retraction Γ t = cong E.from-value (Retraction.retraction (E.context (snd Γ)) (E.value t))
reify-complete : (Γ : Con) {t u A B : Native.Term (length Γ)}
  (ht : Native.Typ (native Γ) t A) (hu : Native.Typ (native Γ) u B)
  → Native.Beta t u → reify Γ t ht ≡ reify Γ u hu
reify-complete Γ ht hu eq = cong E.from-value (Retraction.complete (E.context (snd Γ)) ht hu eq)
reify-reflect : (Γ : Con) {t u A B : Native.Term (length Γ)}
  (ht : Native.Typ (native Γ) t A) (hu : Native.Typ (native Γ) u B)
  → reify Γ t ht ≡ reify Γ u hu → Native.Beta t u
reify-reflect Γ ht hu eq = Retraction.reflect (E.context (snd Γ)) ht hu (cong E.value eq)

-- Arbitrary original well-formed contexts enter the presentation as well.
module Original {Γ : Native.Context n} (wf : Native.WellFormed Γ) where
  private module Q = Quotation.Original wf
  context : Con
  context = n , E.from-context Q.normal-context
  quote-term : (t : Native.Term n) {A : Native.Term n} → Native.Typ Γ t A → Tm context
  quote-term t h = E.from-value (Q.reify t h)
  complete : {t u A B : Native.Term n} (ht : Native.Typ Γ t A) (hu : Native.Typ Γ u B)
    → Native.Beta t u → quote-term t ht ≡ quote-term u hu
  complete ht hu eq = cong E.from-value (Q.beta-complete ht hu eq)
  reflect : {t u A B : Native.Term n} (ht : Native.Typ Γ t A) (hu : Native.Typ Γ u B)
    → quote-term t ht ≡ quote-term u hu → Native.Beta t u
  reflect ht hu eq = Q.beta-reflect ht hu (cong E.value eq)


normalization-sound : (Γ : Con) (t : Code.Code (length Γ)) (c : Annotations.Coherent (native Γ) t)
  → Raw.Steps (Annotations.expand t) (read (normalize Γ t c))
normalization-sound Γ = DirectSound.forward (E.context (snd Γ))
normalization-complete : (Γ : Con) (t u : Code.Code (length Γ))
  (ct : Annotations.Coherent (native Γ) t) (cu : Annotations.Coherent (native Γ) u)
  → Native.Beta (Annotations.expand t) (Annotations.expand u) → normalize Γ t ct ≡ normalize Γ u cu
normalization-complete Γ t u ct cu eq = cong E.from-value (Direct.beta-complete (E.context (snd Γ)) t u ct cu eq)
normalization-reflect : (Γ : Con) (t u : Code.Code (length Γ))
  (ct : Annotations.Coherent (native Γ) t) (cu : Annotations.Coherent (native Γ) u)
  → normalize Γ t ct ≡ normalize Γ u cu → Native.Beta (Annotations.expand t) (Annotations.expand u)
normalization-reflect Γ t u ct cu eq = DirectSound.reflect (E.context (snd Γ)) t u ct cu (cong E.value eq)

quotation-agreement : (Γ : Con) (t : Code.Code (length Γ)) (c : Annotations.Coherent (native Γ) t)
  {A : Native.Term (length Γ)} (h : Native.Typ (native Γ) (Annotations.expand t) A)
  → normalize Γ t c ≡ reify Γ (Annotations.expand t) h
quotation-agreement Γ t c h = cong E.from-value (Agreement.agreement (E.context (snd Γ)) t c h)
