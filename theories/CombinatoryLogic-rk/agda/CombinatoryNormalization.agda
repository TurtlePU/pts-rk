{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalization where

-- Totality of the concrete binder-free outer traversal under original native
-- typing and the explicit annotation conditions. The conditions contain no
-- successful-computation or normalization premise. All native syntax occurs
-- in this correctness proof, never in the executing evaluator.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import Cubical.Data.Maybe using (just)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryPrefixReannotation as P
import CombinatoryRawBracket as R
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalTemplateInputs as Inputs
import CombinatoryCanonicalRenaming as Rename
import CombinatoryCanonicalReadback as Read
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryCanonicalCatalogueProofs as CatalogueProof
import CombinatoryAnnotationCoherence as Annotation
import CombinatoryHereditary as H
import CombinatoryHereditaryCorrectness as Correct
import DependentBracketImages as I
import DependentStrongImages as S
import DependentCombinatoryReadback as ImageRead
import NativeTyping as Native
import NativeRanks as Rank
import NativeInversion as Inversion
import NativeConfluence as Confluence
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat
open Correct.Evaluated

private
  application-computes : (Δ : C.Context n) (a b : Nat) (D E f x D′ E′ f′ x′ : T.Code n)
    → H.normalize Δ D ≡ just D′ → H.normalize Δ E ≡ just E′
    → H.normalize Δ f ≡ just f′ → H.normalize Δ x ≡ just x′
    → H.normalize Δ (T.application a b D E f x) ≡ H.apply (H.hereditary a) Δ a b D′ E′ f′ x′
  application-computes Δ a b D E f x D′ E′ f′ x′ de ee fe xe =
    cong (λ z → P.choose z (λ D′ → P.choose (H.normalize Δ E)
      (λ E′ → P.choose (H.normalize Δ f) (λ f′ → P.choose (H.normalize Δ x)
        (λ x′ → H.apply (H.hereditary a) Δ a b D′ E′ f′ x′))))) de
    ∙ cong (λ z → P.choose z (λ E′ → P.choose (H.normalize Δ f)
      (λ f′ → P.choose (H.normalize Δ x) (λ x′ → H.apply (H.hereditary a) Δ a b D′ E′ f′ x′)))) ee
    ∙ cong (λ z → P.choose z (λ f′ → P.choose (H.normalize Δ x)
      (λ x′ → H.apply (H.hereditary a) Δ a b D′ E′ f′ x′))) fe
    ∙ cong (λ z → P.choose z (λ x′ → H.apply (H.hereditary a) Δ a b D′ E′ f′ x′)) xe

  atom-readback : (h : A.CatalogueAtom)
    → Raw.Steps (I.expand (R.atom-code {zero} h)) (Read.read (Inputs.catalogue-normal h))
  atom-readback h = Confluence.beta-to-normal
    (Native.beta-trans (Native.beta-sym (Confluence.steps-beta (CatalogueProof.forward h)))
      (Confluence.steps-beta (S.readback-sound (N.strong (Inputs.catalogue-normal h)))))
    (S.readback-normal (N.strong (Inputs.catalogue-normal h)))

  atom-expanded-closed : (h : A.CatalogueAtom)
    → Raw.rename {zero} {n} (λ ()) (I.expand (R.atom-code h)) ≡ I.expand (R.atom-code h)
  atom-expanded-closed (A.base (A.K a b)) = sym (I.expand-rename {m = zero} (λ ()) (R.atom-code (A.base (A.K a b))))
  atom-expanded-closed (A.base (A.P a b)) = sym (I.expand-rename {m = zero} (λ ()) (R.atom-code (A.base (A.P a b))))
  atom-expanded-closed (A.base (A.S a b c)) = sym (I.expand-rename {m = zero} (λ ()) (R.atom-code (A.base (A.S a b c))))
  atom-expanded-closed (A.classifier h) = sym (I.expand-rename {m = zero} (λ ()) (R.atom-code (A.classifier h)))
  atom-expanded-closed (A.stage s) = sym (I.expand-rename {m = zero} (λ ()) (R.atom-code (A.stage s)))
  atom-expanded-closed (A.I1 a) = sym (I.expand-rename {m = zero} (λ ()) (R.atom-code (A.I1 a)))
  atom-expanded-closed (A.I6 a b) = sym (I.expand-rename {m = zero} (λ ()) (R.atom-code (A.I6 a b)))
  atom-expanded-closed (A.I7 a b) = sym (I.expand-rename {m = zero} (λ ()) (R.atom-code (A.I7 a b)))
  atom-expanded-closed (A.P3 a b c) = sym (I.expand-rename {m = zero} (λ ()) (R.atom-code (A.P3 a b c)))

normalizes : {Γ : Native.Context n} {t : T.Code n} {V : Native.Term n}
  → (Δ : C.Context n) → Native.WellFormed Γ → Annotation.Coherent Γ t
  → Native.Typ Γ (Annotation.expand t) V
  → Correct.Evaluated (H.normalize Δ t) (Annotation.expand t)
normalizes Δ wf (Annotation.universe i) ht = Correct.evaluated (T.universe i) (N.universe i) refl Raw.done
normalizes Δ wf (Annotation.free i) ht = Correct.evaluated (T.var i) (N.neutral (N.free i)) refl Raw.done
normalizes Δ wf (Annotation.atom h) ht = Correct.evaluated
  (T.rename (λ ()) (Catalogue.canonical h)) (Rename.closed (Inputs.catalogue-normal h)) refl forwards
  where
  forwards = subst2 Raw.Steps (atom-expanded-closed h)
    (sym (Read.rename-readback Rename.empty (Inputs.catalogue-normal h)))
    (ImageRead.rename-steps (λ ()) (atom-readback h))
normalizes {Γ = Γ} Δ wf
  (Annotation.application {a = a} {b = b} {D = D} {E = E} {f = f} {x = x} cD cE cf cx hD Etype hE hxD) ht
  with Inversion.app-inversion ht
... | Domain , Family , hf , hx , eq = Correct.evaluated (output applied) (normal applied)
    (application-computes Δ a b D E f x (output dr) (output er) (output fr) (output xr)
      (computes dr) (computes er) (computes fr) (computes xr) ∙ computes applied)
    (Raw.steps-trans (Raw.steps-app (reduces fr) (reduces xr)) (reduces applied))
  where
  dr = normalizes Δ wf cD hD
  er = normalizes Δ wf cE hE
  fr = normalizes Δ wf cf hf
  xr = normalizes Δ wf cx hx
  argument-rank = Rank.type-rank-reduction wf (Annotation.expand D , hxD , hD) (reduces xr)
  applied = Correct.application-total a Δ a b (output dr) (output er) (normal fr) (normal xr)
    wf (Correct.typed wf hf fr) (Correct.typed wf hx xr) argument-rank

-- The established canonicity is readback equality. Literal equality of whole
-- annotated output records requires the remaining metadata reconstruction.
readbacks-agree : {run₁ run₂ : Cubical.Data.Maybe.Maybe (T.Code n)} {t u : Native.Term n}
  (r₁ : Correct.Evaluated run₁ t) (r₂ : Correct.Evaluated run₂ u)
  → Native.Beta t u → Read.read (normal r₁) ≡ Read.read (normal r₂)
readbacks-agree r₁ r₂ eq = Confluence.normal-results-coherent eq (reduces r₁) (reduces r₂)
  (S.readback-normal (N.strong (normal r₁))) (S.readback-normal (N.strong (normal r₂)))
