{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryStrongClassifiers where

-- Source sort derivations for every fixed atom classifier. The only
-- nonliteral finite table equation compares already-Strong catalogue images;
-- its proof constructs source equality, rather than assuming reflection.
open import PTSPrelude
import CombinatoryStrongDeduction as S
import CombinatorySourceEquality as E
import CombinatoryStrongRenaming as Renaming
import CombinatoryAnnotatedCode as A
import CombinatoryRawBracket as Raw
import CombinatoryCanonicalStages as Stages
import CombinatoryCanonicalStagesProofs as StagesProofs
import CatalogueStages as St
import DependentBracketImages as Runtime
import DependentStrongImages as Strong
import DependentStrongEquality as Base
import DependentCombinatoryMachine as Machine
import NativeCatalogueTelescope as Native
import NativeTyping as N
import NativeConfluence as Confluence
import NativeInversion as Inversion
private variable n : Nat

private
  classifier-sort-code : (s : St.Scheme)
    → Base._≈_ (Raw.erase (Stages.stage (St.classifier-code (St.classifier-code s))))
      (Runtime.atom (Machine.universe (St.type-rank s)))
  classifier-sort-code s = Base.strong-complete
    (StagesProofs.stage-strong (St.classifier-code (St.classifier-code s)))
    (Strong.universe (St.type-rank s))
    (N.beta-trans (Confluence.steps-beta
        (StagesProofs.stage-forward (St.classifier-code (St.classifier-code s))))
      (Inversion.beta-path (Native.classifier-exact (St.classifier-code s)
        ∙ Native.classifier-type-exact s)))

classifier-sort-equality : (s : St.Scheme)
  → E._≈_ (Runtime.stage-atom {n} (St.classifier-code (St.classifier-code s)))
    (Runtime.atom (Machine.universe (St.type-rank s)))
classifier-sort-equality s = E.trans≈ (E.reconstruction (A.stage (St.classifier-code (St.classifier-code s))))
  (Renaming.rename-runtime-equality (λ ()) (E.basic (classifier-sort-code s)))

classifier-sorted : (Γ : S.Context n) (h : A.CatalogueAtom)
  → S.Typ Γ (S.classifier h) (S.universe (A.catalogue-rank h))
classifier-sorted Γ (A.base (A.K a b)) = S.atom-rule (A.classifier _)
classifier-sorted Γ (A.base (A.P a b)) = S.atom-rule (A.classifier _)
classifier-sorted Γ (A.base (A.S a b c)) = S.atom-rule (A.classifier _)
classifier-sorted Γ (A.classifier h) = S.universe-rule _
classifier-sorted Γ (A.stage s) = S.conversion-rule
  (S.atom-rule (A.stage (St.classifier-code s)))
  (S.universe-rule (St.type-rank s)) (classifier-sort-equality s)
classifier-sorted Γ (A.I1 a) = S.atom-rule (A.classifier _)
classifier-sorted Γ (A.I6 a b) = S.atom-rule (A.classifier _)
classifier-sorted Γ (A.I7 a b) = S.atom-rule (A.classifier _)
classifier-sorted Γ (A.P3 a b c) = S.atom-rule (A.classifier _)
