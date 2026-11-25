{-# OPTIONS --cubical --safe --guardedness #-}
module NominalDirectStages where

-- All catalogue exposure classifiers use the same guard-free finite target
-- telescope. Their ordinary native code is proved from target operation laws.
open import PTSPrelude
open import NominalModel using (Model)
import NominalModelCodes as Codes
import NominalTotalDecoder as Decoder
import NominalTotalApplication as Application
import NominalReflexiveProjections as Projections
import NominalAdaptedCodes as AdaptedCodes
import NominalContextSDirect as S
import NominalKPTypes as KP
import NominalStageTelescope as Tel
import NominalTelescopeReadout as Full
import NominalStructure
import NominalOperations as N
import CatalogueBasis as B
import CatalogueStages as St
import NativeCatalogueTelescope as Raw
import NormalizedStageAtoms as Atoms
import NormalizedFamilies as F
import NormalizedNaturalModel as Native
import BoundedReduction as R

module Stages (model : Model) (decoder : Decoder.TotalDecoder model)
  (application : Application.TotalApplication model) (Γ : N.Con) where
  private
    adapted = Projections.Adapt.toModel (Decoder.toModel model decoder)
  open NominalStructure.Structure adapted
  open NominalStructure using (code)
  open Tel.Telescope adapted

  fixed : (h : B.Atom) → Tel Γ (St.domain-ranks h)
  fixed (B.K a b) = step (universe a) (step (universe b) (step K.A₁ (step K.B₂ done)))
    where module K = KP.Types.KTemplate adapted Γ a b
  fixed (B.P a b) = step (universe a) (step (Pi (varEl a) (universe b)) done)
  fixed (B.S a b c) = step (universe a) (step T.BCode (step T.CCode (step T.F (step T.G (step T.A₇ done)))))
    where module T = S.Recipes.Type model decoder application Γ a b c
  fixed (B.I1 a) = step (universe a) (step (varEl a) done)
  fixed (B.I6 a b) = step (universe a) done
  fixed (B.I7 a b) = step (universe a) (step (varEl a) done)
  fixed (B.P3 a b c) = step (universe a) done

  open Full.Telescope adapted public using (remaining; domain-type)

  tail : (h : B.Atom) → Ty (end (fixed h)) (St.tail-rank h)
  tail (B.K a b) = KP.Types.KTemplate.result adapted Γ a b
  tail (B.P a b) = universe (max (suc a) b)
  tail (B.S a b c) = S.Recipes.Type.body model decoder application Γ a b c
  tail (B.I1 a) = subTy (varEl a) (wk (varEl a))
  tail (B.I6 a b) = universe (suc a)
  tail (B.I7 a b) = universe zero
  tail (B.P3 a b c) = universe (suc (suc a))

  scheme-type : (s : St.Scheme) → Ty Γ (St.type-rank s)
  scheme-type (St.full h e) = fold (prefix (fixed h) e)
    (universe (St.suffix-rank (St.domain-ranks h) (St.tail-rank h) e))
  scheme-type (St.sort-tail h k e d) = fold (prefix (prefix (fixed h) k) e)
    (universe (St.suffix-rank (St.take-ranks (St.domain-ranks h) k) zero e))
  scheme-type (St.domain-prefix h j e) = fold (prefix (domain (fixed h) j) e)
    (universe (St.suffix-rank (St.domain-prefix-ranks (St.domain-ranks h) j) (St.domain-rank (St.domain-ranks h) j) e))

  module Literal (laws : Codes.CodeLaws adapted) where
    open Codes.Laws adapted laws
    open Tel.Agreement adapted laws

    private
      module Read = Full.Telescope adapted
      module Reads = Read.Agreement laws
    abstract
      fixed-full : (h : B.Atom) → Read.read (fixed h) (tail h) ≡ Raw.fixed h
      fixed-full (B.K a b) = cong₂ Raw.bind (universe-code a)
        (cong₂ Raw.bind (universe-code b) (cong₂ Raw.bind K.A-code
          (cong₂ Raw.bind K.B-code (cong Raw.end K.result-code))))
        where module K = KP.Comparison.KProof adapted laws Γ a b
      fixed-full (B.P a b) = cong₂ Raw.bind (universe-code a)
        (cong₂ Raw.bind (Pi-code (varEl a) (universe b) ∙ cong₂ R.pi (varEl-code a) (universe-code b))
          (cong Raw.end (universe-code (max (suc a) b))))
      fixed-full (B.S a b c) = cong₂ Raw.bind (universe-code a)
        (cong₂ Raw.bind T.BCode-code (cong₂ Raw.bind T.CCode-code (cong₂ Raw.bind T.F-code
          (cong₂ Raw.bind T.G-code (cong₂ Raw.bind T.A₇-code (cong Raw.end T.result-code))))))
        where module T = S.Recipes.Literal model decoder application laws Γ a b c
      fixed-full (B.I1 a) = cong₂ Raw.bind (universe-code a) (cong₂ Raw.bind (varEl-code a)
        (cong Raw.end (weaken-code (varEl a) (varEl a) ∙ cong R.shift (varEl-code a))))
      fixed-full (B.I6 a b) = cong₂ Raw.bind (universe-code a) (cong Raw.end (universe-code (suc a)))
      fixed-full (B.I7 a b) = cong₂ Raw.bind (universe-code a)
        (cong₂ Raw.bind (varEl-code a) (cong Raw.end (universe-code zero)))
      fixed-full (B.P3 a b c) = cong₂ Raw.bind (universe-code a) (cong Raw.end (universe-code (suc (suc a))))

      prefix-full : (h : B.Atom) (k : R.Fin (suc (St.arity h))) (d : Nat)
        → Read.read (prefix (fixed h) k) (universe d) ≡ Raw.cut (Raw.fixed h) k d
      prefix-full h k d = Reads.prefix-code (fixed h) (tail h) k d
        ∙ cong (λ ts → Raw.cut ts k d) (fixed-full h)

      domain-full : (h : B.Atom) (j : R.Fin (St.arity h))
        → Read.read (domain (fixed h) j) (domain-type (fixed h) j) ≡ Raw.domain-telescope (Raw.fixed h) j
      domain-full h j = Reads.domain-code (fixed h) (tail h) j
        ∙ cong (λ ts → Raw.domain-telescope ts j) (fixed-full h)

      full-remaining : (h : B.Atom) (e : R.Fin (suc (St.arity h)))
        → Read.read (prefix (fixed h) e) (remaining (fixed h) (tail h) e) ≡ Full.residual (Raw.fixed h) e
      full-remaining h e = Reads.remaining-code (fixed h) (tail h) e ∙ cong (λ ts → Full.residual ts e) (fixed-full h)

      sort-remaining : (h : B.Atom) (k : R.Fin (suc (St.arity h))) (e : R.Fin (suc (St.index k))) (d : Nat)
        → Read.read (prefix (prefix (fixed h) k) e) (remaining (prefix (fixed h) k) (universe d) e)
          ≡ Full.residual (Raw.cut (Raw.fixed h) k d) e
      sort-remaining h k e d = Reads.remaining-code (prefix (fixed h) k) (universe d) e
        ∙ cong (λ ts → Full.residual ts e) (prefix-full h k d)

      domain-remaining : (h : B.Atom) (j : R.Fin (St.arity h)) (e : R.Fin (suc (St.index j)))
        → Read.read (prefix (domain (fixed h) j) e) (remaining (domain (fixed h) j) (domain-type (fixed h) j) e)
          ≡ Full.residual (Raw.domain-telescope (Raw.fixed h) j) e
      domain-remaining h j e = Reads.remaining-code (domain (fixed h) j) (domain-type (fixed h) j) e
        ∙ cong (λ ts → Full.residual ts e) (domain-full h j)

      fixed-agrees : (h : B.Atom) → Agrees (fixed h) (Raw.fixed h)
      fixed-agrees (B.K a b) = cong₂ Raw.bind (universe-code a)
        (cong₂ Raw.bind (universe-code b) (cong₂ Raw.bind K.A-code (cong₂ Raw.bind K.B-code refl)))
        where module K = KP.Comparison.KProof adapted laws Γ a b
      fixed-agrees (B.P a b) = cong₂ Raw.bind (universe-code a)
        (cong₂ Raw.bind (Pi-code (varEl a) (universe b) ∙ cong₂ R.pi (varEl-code a) (universe-code b)) refl)
      fixed-agrees (B.S a b c) = cong₂ Raw.bind (universe-code a)
        (cong₂ Raw.bind T.BCode-code (cong₂ Raw.bind T.CCode-code (cong₂ Raw.bind T.F-code
          (cong₂ Raw.bind T.G-code (cong₂ Raw.bind T.A₇-code refl)))))
        where module T = S.Recipes.Literal model decoder application laws Γ a b c
      fixed-agrees (B.I1 a) = cong₂ Raw.bind (universe-code a) (cong₂ Raw.bind (varEl-code a) refl)
      fixed-agrees (B.I6 a b) = cong₂ Raw.bind (universe-code a) refl
      fixed-agrees (B.I7 a b) = cong₂ Raw.bind (universe-code a) (cong₂ Raw.bind (varEl-code a) refl)
      fixed-agrees (B.P3 a b c) = cong₂ Raw.bind (universe-code a) refl

      scheme-type-code : (s : St.Scheme) → code (scheme-type s) ≡ Raw.declared-type s
      scheme-type-code (St.full h e) = exposed-type-code (fixed h) (Raw.fixed h) (fixed-agrees h) e
      scheme-type-code (St.sort-tail h k e d) = exposed-type-code (prefix (fixed h) k)
        (Raw.cut (Raw.fixed h) k d) (prefix-agrees (fixed h) (Raw.fixed h) (fixed-agrees h) k d) e
      scheme-type-code (St.domain-prefix h j e) = exposed-type-code (domain (fixed h) j)
        (Raw.domain-telescope (Raw.fixed h) j) (domain-agrees (fixed h) (Raw.fixed h) (fixed-agrees h) j) e

      scheme-type-agrees : (s : St.Scheme) → scheme-type s ≡ N.ty (Atoms.stageType (N.rawCon Γ) s)
      scheme-type-agrees s = cong (N.ty {Γ} {St.type-rank s})
        (F.nf-path {Γ = Native.context (N.rawCon Γ)}
          {t = N.rawTy (scheme-type s)} {u = Atoms.stageType (N.rawCon Γ) s} (scheme-type-code s))

  module Agreement (codes : Codes.CodeLaws model) where
    open Literal (AdaptedCodes.adapt model decoder codes) public
