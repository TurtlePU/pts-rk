{-# OPTIONS --cubical --safe --guardedness #-}
module NominalCatalogueStages where
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
open import NominalModel using (Model)
open import NominalModelCodes using (CodeLaws)
open import NominalModelApplication using (Application)
import NominalModelCodes as Codes
import NominalModelSClassifier as S
import NominalKPTypes as KP
import NominalStageTelescope as Tel
import NominalStructure
import NominalOperations as N
import CatalogueBasis as B
import CatalogueStages as St
import NativeCatalogueTelescope as Raw
import NormalizedStageAtoms as Atoms
import NormalizedFamilies as F
import NormalizedNaturalModel as Native
import BoundedReduction as R

module Stages (m : Model) (laws : CodeLaws m) (op : Application m) (Γ : N.Con) where
  open NominalStructure.Structure m
  open NominalStructure using (code)
  open Codes.Laws m laws
  open Tel.Telescope m
  open Tel.Agreement m laws

  ClassifierGuard : B.Atom → Set
  ClassifierGuard (B.S a b c) = S.Template.Guards m laws op Γ a b c
  ClassifierGuard _ = Unit

  fixed : (h : B.Atom) → ClassifierGuard h → Tel Γ (St.domain-ranks h)
  fixed (B.K a b) g = step (universe a) (step (universe b) (step K.A₁ (step K.B₂ done)))
    where module K = KP.Types.KTemplate m Γ a b
  fixed (B.P a b) g = step (universe a) (step (Pi (varEl a) (universe b)) done)
  fixed (B.S a b c) (pB , pC , pCx , pCw , pG , pD , pDx) =
    step (universe a) (step S₀.BCode (step S₆.CCode (step S₆.F (step S₆.G (step S₆.A₇ done)))))
    where
    module S₀ = S.Template m laws op Γ a b c
    module S₆ = S₀.Six pB pC pCx pCw pG pD pDx
  fixed (B.I1 a) g = step (universe a) (step (varEl a) done)
  fixed (B.I6 a b) g = step (universe a) done
  fixed (B.I7 a b) g = step (universe a) (step (varEl a) done)
  fixed (B.P3 a b c) g = step (universe a) done

  head : St.Scheme → B.Atom
  head (St.full h e) = h
  head (St.sort-tail h k e d) = h
  head (St.domain-prefix h j e) = h
  Guard : St.Scheme → Set
  Guard s = ClassifierGuard (head s)

  scheme-type : (s : St.Scheme) → Guard s → Ty Γ (St.type-rank s)
  scheme-type (St.full h e) g = fold (prefix (fixed h g) e)
    (universe (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e))
  scheme-type (St.sort-tail h k e d) g = fold (prefix (prefix (fixed h g) k) e)
    (universe (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e))
  scheme-type (St.domain-prefix h j e) g = fold (prefix (domain (fixed h g) j) e)
    (universe (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e))

  abstract
    fixed-agrees : (h : B.Atom) (g : ClassifierGuard h) → Agrees (fixed h g) (Raw.fixed h)
    fixed-agrees (B.K a b) g = cong₂ Raw.bind (universe-code a)
      (cong₂ Raw.bind (universe-code b)
        (cong₂ Raw.bind K.A-code (cong₂ Raw.bind K.B-code refl)))
      where module K = KP.Comparison.KProof m laws Γ a b
    fixed-agrees (B.P a b) g = cong₂ Raw.bind (universe-code a)
      (cong₂ Raw.bind (Pi-code (varEl a) (universe b) ∙ cong₂ R.pi (varEl-code a) (universe-code b)) refl)
    fixed-agrees (B.S a b c) (pB , pC , pCx , pCw , pG , pD , pDx) =
      cong₂ Raw.bind (universe-code a) (cong₂ Raw.bind S₀.BCode-code
        (cong₂ Raw.bind S₆.CCode-code (cong₂ Raw.bind S₆.F-code
          (cong₂ Raw.bind S₆.G-code (cong₂ Raw.bind S₆.A₇-code refl)))))
      where
      module S₀ = S.Template m laws op Γ a b c
      module S₆ = S₀.Six pB pC pCx pCw pG pD pDx
    fixed-agrees (B.I1 a) g = cong₂ Raw.bind (universe-code a) (cong₂ Raw.bind (varEl-code a) refl)
    fixed-agrees (B.I6 a b) g = cong₂ Raw.bind (universe-code a) refl
    fixed-agrees (B.I7 a b) g = cong₂ Raw.bind (universe-code a) (cong₂ Raw.bind (varEl-code a) refl)
    fixed-agrees (B.P3 a b c) g = cong₂ Raw.bind (universe-code a) refl

    scheme-type-code : (s : St.Scheme) (g : Guard s) → code (scheme-type s g) ≡ Raw.declared-type s
    scheme-type-code (St.full h e) g = exposed-type-code (fixed h g) (Raw.fixed h) (fixed-agrees h g) e
    scheme-type-code (St.sort-tail h k e d) g = exposed-type-code (prefix (fixed h g) k)
      (Raw.cut (Raw.fixed h) k d) (prefix-agrees (fixed h g) (Raw.fixed h) (fixed-agrees h g) k d) e
    scheme-type-code (St.domain-prefix h j e) g = exposed-type-code (domain (fixed h g) j)
      (Raw.domain-telescope (Raw.fixed h) j) (domain-agrees (fixed h g) (Raw.fixed h) (fixed-agrees h g) j) e

    scheme-type-agrees : (s : St.Scheme) (g : Guard s)
      → scheme-type s g ≡ N.ty (Atoms.stageType (N.rawCon Γ) s)
    scheme-type-agrees s g = cong (N.ty {Γ} {St.type-rank s})
      (F.nf-path {Γ = Native.context (N.rawCon Γ)}
        {t = N.rawTy (scheme-type s g)} {u = Atoms.stageType (N.rawCon Γ) s} (scheme-type-code s g))
