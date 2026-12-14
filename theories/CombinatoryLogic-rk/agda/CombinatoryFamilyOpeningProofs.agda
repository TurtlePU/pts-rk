{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFamilyOpeningProofs where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import Cubical.Data.Maybe as Maybe
open import Cubical.Data.Maybe using (just)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryFamilyOpening as Family
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalReadback as Read
import CombinatoryCanonicalRenaming as Rename
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as Views
import CombinatoryHereditaryCorrectness as Correct
import DependentCombinatoryReadback as ImageRead
import NativeTyping as Native
import NativeInversion as Inversion
import NativeConfluence as Confluence
import NativeSubstitution as Sub
import BoundedReduction as Raw
open import Cubical.Data.Empty using (rec)
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

opening-total : {Γ : Native.Context n} (Δ : C.Context n) (a b : Nat)
  (D : T.Code n) {E : T.Code n} (nD : N.Normal D) (nE : N.Normal E)
  → Native.Typ Γ (Read.read nE) (Raw.pi (Read.read nD) (Raw.U b))
  → Correct.Evaluated (Family.open-family Δ a b D E)
    (Raw.app (Raw.shift (Read.read nE)) (Raw.var fzero))
opening-total Δ a b D nD (N.universe i) hE = rec (Confluence.sort-not-pi (Inversion.universe-inversion hE))
opening-total Δ a b D {E} nD (N.neutral p) hE = Correct.evaluated
  (Family.neutral-body Δ a b D E) (N.neutral (N.application (Rename.neutral Rename.weakening p) (N.neutral (N.free fzero))))
  (cong (Maybe.rec (just (Family.neutral-body Δ a b D E)) (λ view → just (H.Function.body view))) (N.neutral-function p))
  (subst (Raw.Steps (Raw.app (Raw.shift (Read.read (N.neutral p))) (Raw.var fzero)))
    (sym (cong (λ t → Raw.app t (Raw.var fzero)) (Read.weakening (N.neutral p)))) Raw.done)
opening-total Δ a b D nD (N.product Ψ c d A body nA nb) hE with Inversion.pi-inversion hE
... | u , v , hA , hb , eq = rec (Confluence.sort-not-pi eq)
opening-total Δ a b D nD (N.function Ψ c A body nA nb) hE = Correct.evaluated body nb
  (cong (Maybe.rec (just (Family.neutral-body Δ a b D (C.compile-fixed Ψ c A body)))
      (λ view → just (H.Function.body view))) (Views.function-compile A.classifier-program Ψ c A body))
  (subst (Raw.Steps _) (ImageRead.opening-identity (Read.read nb)) (Raw.next Raw.beta Raw.done))

opening-typed : {Γ : Native.Context n} (Δ : C.Context n) (a b : Nat)
  (D : T.Code n) {E : T.Code n} (nD : N.Normal D) (nE : N.Normal E)
  (wf : Native.WellFormed Γ) (hD : Native.Typ Γ (Read.read nD) (Raw.U a))
  (hE : Native.Typ Γ (Read.read nE) (Raw.pi (Read.read nD) (Raw.U b)))
  → Native.Typ (Native.extend Γ (Read.read nD))
    (Read.read (Correct.Evaluated.normal (opening-total Δ a b D nD nE hE))) (Raw.U b)
opening-typed Δ a b D nD nE wf hD hE = Correct.typed (Native.wf-extend wf hD)
  (Native.application (Sub.weakening hE) (Native.lookup-var fzero)) (opening-total Δ a b D nD nE hE)
