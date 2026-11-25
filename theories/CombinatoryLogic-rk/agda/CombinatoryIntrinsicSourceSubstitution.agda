{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicSourceSubstitution where

-- A genuine source substitution and actual realizations of its finite images
-- yield the independent dependent-substitution certificate. Original typing
-- of the images is derived, not supplied as an extra admissibility premise.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import BoundedReduction as Raw
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryRealizedAlgebra as R
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryRealizationSubstitution as Realization
import CombinatoryDeclarationRealization as Declarations
import CombinatoryAnnotatedOpening as Opening
import CombinatoryAnnotatedOpeningProofs as OpeningProof
import CombinatoryAnnotatedBracketProofs as BracketProof
import CombinatoryRawBracket as Erase
import DependentBracketImages as Image
import CombinatoryNativeAnnotations as An
import CombinatoryExpansionTyping as E
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicCertificatesNative as CN
import CombinatoryIntrinsicSource as Source
private module S = A.CatalogueSource
private module Decl = Declarations.Catalogue
private variable n m : Nat

expand-rename : (ρ : Fin m → Fin n) (t : S.Code m)
  → An.expand (S.rename ρ t) ≡ Raw.rename ρ (An.expand t)
expand-rename ρ t = cong Image.expand (BracketProof.erase-rename ρ t) ∙ Image.expand-rename ρ (Erase.erase t)
expand-replace : (ρ : Fin m → S.Code n) (t : S.Code m)
  → An.expand (Opening.replace ρ t) ≡ Raw.replace (λ i → An.expand (ρ i)) (An.expand t)
expand-replace ρ t = cong Image.expand (OpeningProof.erase-replace ρ t) ∙ Image.expand-replace (λ i → Erase.erase (ρ i)) (Erase.erase t)

expand-declaration : (Ω : S.Context n) (i : Fin n)
  → An.expand (snd (S.declaration Ω i)) ≡ N.lookup (CN.context (Source.context Ω)) i
expand-declaration S.empty ()
expand-declaration (S.extend Ω r D v rd p) i = St.fin-cases
  (λ i → An.expand (snd (S.declaration (S.extend Ω r D v rd p) i))
    ≡ N.lookup (CN.context (Source.context (S.extend Ω r D v rd p))) i) i
  (expand-rename fsuc D ∙ cong Raw.shift (sym (CN.expand-agrees D)))
  (λ j → expand-rename fsuc (snd (S.declaration Ω j)) ∙ cong Raw.shift (expand-declaration Ω j))

images-at : (σ : C.Images n m) (i : Fin m) → E.at (C.images σ) i ≡ C.expand (C.at σ i)
images-at C.nil ()
images-at (C.cons t σ) i = St.fin-cases
  (λ i → E.at (C.images (C.cons t σ)) i ≡ C.expand (C.at (C.cons t σ) i)) i refl (images-at σ)

module Interpret (readout : Sound.Readout)
  (extend-point : ∀ {n} (Ω : S.Context n) (r : Nat) (D : S.Code n) (v : Q.Tm (S.world Ω))
    (rd : S.Realizes Ω D v) (p : Q.tyOf v ≡ (zero , Q.U r))
    → Sound.Readout.context readout (S.extend Ω r D v rd p)
      ≡ N.extend (Sound.Readout.context readout Ω) (Sound.Readout.subject readout Ω v)) where
  private
    module I = Sound.Readout readout
    module Original = Sound.Interpret readout
    module Transfer = Source.Interpret readout extend-point

  variables-coherent : (Ω : S.Context n) (σ : C.Images n m)
    (values : Fin m → Q.Tm (S.world Ω))
    → ((i : Fin m) → S.Realizes Ω (C.at σ i) (values i))
    → C.CoherentImages (Source.context Ω) σ
  variables-coherent Ω C.nil values rs = C.nil
  variables-coherent Ω (C.cons t σ) values rs = C.cons
    (CN.coherent-complete (Source.coherent-map (Transfer.Bridge.into (Transfer.contexts Ω))
      (Sound.Input.coherent (Original.input-of (rs fzero)))))
    (variables-coherent Ω σ (λ i → values (fsuc i)) (λ i → rs (fsuc i)))

  image-typed : (Ω : S.Context n) (Ψ : S.Context m)
    (σ : Q.Sub (S.world Ω) (S.world Ψ)) (codes : C.Images n m)
    → ((i : Fin m) → S.Realizes Ω (C.at codes i) (Q.subTm (S.environment Ψ i) σ))
    → Sub.TypedSub (CN.context (Source.context Ψ)) (CN.context (Source.context Ω)) (E.at (C.images codes))
  image-typed Ω Ψ σ codes variables i =
    let d = Decl.classify Ψ i
        r = fst (S.declaration Ψ i)
        D = snd (S.declaration Ψ i)
        dv = Decl.value d
        dp = Decl.sorted d
        translated = Opening.replace (C.at codes) D
        realizes = Realization.replace-realizes Ψ Ω (C.at codes) σ variables (Decl.realizes d)
        pD = Q.El-sub-guard r dv dp σ
        A₀ = R.type (Q.subTm dv σ) realizes pD
        px = cong (λ X → Q.subRanked X σ) (Decl.classifies d)
          ∙ (λ j → r , Q.El-sub-derived r dv dp σ j)
        x₀ = R.term (Q.subTm (S.environment Ψ i) σ) (variables i) px
        h = CN.TermEvidence.typed (CN.term-sound (Transfer.term {A = A₀} x₀))
        target = expand-replace (C.at codes) D
          ∙ cong (Raw.replace (λ j → An.expand (C.at codes j))) (expand-declaration Ψ i)
          ∙ Algebra.replace-cong (λ j → An.expand (C.at codes j)) (E.at (C.images codes))
              (λ j → sym (CN.expand-agrees (C.at codes j)) ∙ sym (images-at codes j))
              (N.lookup (CN.context (Source.context Ψ)) i)
    in CN.retype (sym (CN.expand-agrees (C.at codes i)) ∙ sym (images-at codes i)) target h

  substitution : (Ω : S.Context n) (Ψ : S.Context m)
    (σ : Q.Sub (S.world Ω) (S.world Ψ)) (codes : C.Images n m)
    → ((i : Fin m) → S.Realizes Ω (C.at codes i) (Q.subTm (S.environment Ψ i) σ))
    → C.Sub (Source.context Ω) (Source.context Ψ) codes
  substitution Ω Ψ σ codes variables = CN.sub-complete (CN.substitution-evidence
    (CN.context-sound (Transfer.Bridge.good (Transfer.contexts Ω)))
    (CN.context-sound (Transfer.Bridge.good (Transfer.contexts Ψ)))
    (CN.image-sound (variables-coherent Ω codes (λ i → Q.subTm (S.environment Ψ i) σ) variables))
    (image-typed Ω Ψ σ codes variables))
