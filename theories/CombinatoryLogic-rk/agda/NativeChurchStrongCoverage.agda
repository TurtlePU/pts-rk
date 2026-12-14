{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchStrongCoverage where

-- The full243 family realizes ALL four actual Strong sorts through the
-- displayed correspondence. Exact rank/type indices and source witnesses
-- are retained. Existence is propositional; no quotient representative is
-- chosen, and no equality/no-junk of native Church functions is asserted.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
import Cubical.HITs.PropositionalTruncation as PT
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryRepresentationFrames as Frames
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedDirectCertificates as Direct
import CombinatoryDelayedDisplayedCoverage as Coverage
import CombinatoryDelayedDisplayedCorrespondence as Correspondence
import CombinatoryDelayedDisplayedQuotation as Display
import CombinatoryOriginalConstructors as Form
import CombinatoryOriginalSubstitutionQuotation as Substitution
import CombinatoryOriginalOperationReadout as Operations
import CombinatoryRealizationRawSoundness as Sound
import NativeChurchDelayedInterface as Church
import NativeTyping as N
import NominalOperations as Nominal
private module S = Annotated.CatalogueSource

module Interpret (operations : Operations.Operations) (readout : Sound.Readout)
  (scoped : Operations.Scoped operations readout)
  (empty-image : Operations.Operations.Relation operations C.empty Nominal.ε)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : C.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : C.tyOf v ≡ (zero , C.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  module Covered = Coverage.Interpret operations readout scoped extend-point
  module Equality = Correspondence.Interpret operations readout scoped empty-image

  data Witness : Set where
    context : ∀ {Γ} → Covered.Context Γ → Witness
    type : ∀ {Γ r} {F : Frames.Frame Γ} {A : C.Ty Γ r} → Covered.Type F A → Witness
    term : ∀ {Γ} {F : Frames.Frame Γ} {t : C.Tm Γ} → Covered.Term F t → Witness
    substitution : ∀ {Γ Δ} {F : Frames.Frame Γ} {G : Frames.Frame Δ} {σ : C.Sub Γ Δ}
      → Covered.Sub F G σ → Witness

  judgment : Witness → Church.Judgment
  judgment (context p) = Church.context (Covered.Context.code p)
  judgment (type {r = r} {F = F} p) = Church.type (Covered.context-code F) r (Covered.Type.code p)
  judgment (term {F = F} p) = Church.term (Covered.context-code F) (Covered.Term.subject p)
    (Covered.Term.rank p) (Covered.Term.classifier p)
  judgment (substitution {F = F} {G} p) = Church.substitution (Covered.context-code F)
    (Covered.context-code G) (Covered.Sub.code p)

  certificate : (w : Witness) → Church.Certificate (judgment w)
  certificate (context p) = Covered.Context.certificate p
  certificate (type p) = Covered.Type.certificate p
  certificate (term p) = Covered.Term.certificate p
  certificate (substitution p) = Covered.Sub.certificate p

  module Programs = Church.Native.Elimination.Certificates Witness
    (λ w → Church.index (judgment w)) (λ _ → Unit)
    (λ w _ → Church.represented (judgment w) (certificate w))
  open Programs public

  contexts : ∀ {n} (Δ : N.Context n) (r q : Nat) (Γ : C.Con)
    → ∥ Σ (Covered.Context Γ) (λ w → N.Typ Δ (certificate-program r q (context w) tt)
        (certificate-type r q (context w))) ∥₁
  contexts Δ r q Γ = PT.map (λ w → w , certificate-typed Δ r q (context w) tt) (Covered.contexts Γ)

  types : ∀ {n Γ a} (Δ : N.Context n) (r q : Nat) (F : Frames.Frame Γ) (A : C.Ty Γ a)
    → ∥ Σ (Covered.Type F A) (λ w → N.Typ Δ (certificate-program r q (type w) tt)
        (certificate-type r q (type w))) ∥₁
  types Δ r q F A = PT.map (λ w → w , certificate-typed Δ r q (type w) tt) (Covered.types F A)

  terms : ∀ {n Γ} (Δ : N.Context n) (r q : Nat) (F : Frames.Frame Γ) (t : C.Tm Γ)
    → ∥ Σ (Covered.Term F t) (λ w → N.Typ Δ (certificate-program r q (term w) tt)
        (certificate-type r q (term w))) ∥₁
  terms Δ r q F t = PT.map (λ w → w , certificate-typed Δ r q (term w) tt) (Covered.terms F t)

  substitutions : ∀ {n Γ Θ} (Δ : N.Context n) (r q : Nat)
    (F : Frames.Frame Γ) (G : Frames.Frame Θ) (σ : C.Sub Γ Θ)
    → ∥ Σ (Covered.Sub F G σ) (λ w → N.Typ Δ (certificate-program r q (substitution w) tt)
        (certificate-type r q (substitution w))) ∥₁
  substitutions Δ r q F G σ = PT.map
    (λ w → w , certificate-typed Δ r q (substitution w) tt) (Covered.substitutions F G σ)

  -- Every reflected source path yields an actual native equation program
  -- in the SAME family. Conversely the chosen direct certificate implies
  -- the source path by Equality; arbitrary native proof inhabitants are not
  -- converted back to external derivations.
  NativeEquation : ∀ {n} → N.Context n → Nat → Nat → Church.Equation → Set
  NativeEquation Δ r q e = Σ (Church.EquationCertificate e) (λ p →
    N.Typ Δ (Church.Equalities.certificate-program r q e p) (Church.Equalities.certificate-type r q e))

  equation : ∀ {n} (Δ : N.Context n) (r q : Nat) (e : Church.Equation)
    → ∥ Church.EquationCertificate e ∥₁ → ∥ NativeEquation Δ r q e ∥₁
  equation Δ r q e = PT.map (λ p → p , Church.Equalities.certificate-typed Δ r q e p)

  context-path : ∀ {n m} (Δ : N.Context m) (r q : Nat) {Γ Θ : D.Context n}
    (Ω : Display.Context Γ) (Ψ : Display.Context Θ) (p : Direct.Good Γ) (h : Direct.Good Θ)
    → Display.Context.world Ω ≡ Display.Context.world Ψ
    → ∥ NativeEquation Δ r q (Church.context-equation Γ Θ) ∥₁
  context-path Δ r q {Γ = Γ} {Θ = Θ} Ω Ψ p h e = equation Δ r q (Church.context-equation Γ Θ)
    (Iso.inv (Equality.contexts {Γ = Γ} {Δ = Θ} Ω Ψ p h) e)

  type-path : ∀ {n m} (Δ : N.Context m) (r q : Nat) {Γ : D.Context n}
    (Ω : Display.Context Γ) {a b : Nat} {A B : D.Type n}
    (left : Display.Type Ω a A) (right : Display.Type Ω b B)
    (p : Direct.Form Γ a A) (h : Direct.Form Γ b B)
    → _≡_ {A = C.RankedTy (Display.Context.world Ω)} (a , Form.Form.type left) (b , Form.Form.type right)
    → ∥ NativeEquation Δ r q (Church.type-equation Γ a A b B) ∥₁
  type-path Δ r q Ω left right p h e = equation Δ r q _ (Iso.inv (Equality.types Ω left right p h) e)

  term-path : ∀ {n m} (Δ : N.Context m) (r q : Nat) {Γ : D.Context n}
    (Ω : Display.Context Γ) {a b : Nat} {A B : D.Type n} {t u : D.Term n}
    {leftType : Display.Type Ω a A} {rightType : Display.Type Ω b B}
    (left : Display.Term Ω {r = a} {A = A} leftType t) (right : Display.Term Ω {r = b} {A = B} rightType u)
    (p : Direct.Has Γ t a A) (h : Direct.Has Γ u b B)
    → Display.Term.value left ≡ Display.Term.value right
    → ∥ NativeEquation Δ r q (Church.term-equation Γ t a A u b B) ∥₁
  term-path Δ r q Ω left right p h e = equation Δ r q _ (Iso.inv (Equality.terms Ω left right p h) e)

  sub-path : ∀ {n m k} (Δ : N.Context k) (r q : Nat) {Γ : D.Context n} {Θ : D.Context m}
    (Ω : Display.Context Γ) (Ψ : Display.Context Θ) {σ τ : D.Substitution n m}
    (left : Display.Sub Ω Ψ σ) (right : Display.Sub Ω Ψ τ)
    (p : Direct.Sub Γ Θ σ) (h : Direct.Sub Γ Θ τ)
    → Substitution.Result.arrow left ≡ Substitution.Result.arrow right
    → ∥ NativeEquation Δ r q (Church.sub-equation Γ Θ σ τ) ∥₁
  sub-path Δ r q Ω Ψ left right p h e = equation Δ r q _ (Iso.inv (Equality.substitutions Ω Ψ left right p h) e)
