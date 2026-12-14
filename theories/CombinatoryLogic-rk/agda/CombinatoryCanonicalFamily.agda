{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalFamily where

-- Fresh family opening preserves the FULL canonical metadata convention.
-- A function's parsed domain agrees with the supplied domain by original
-- typing uniqueness; a neutral family takes a fresh variable with explicitly
-- canonical constant-universe metadata. This does not add source eta.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst-filler; subst2)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Maybe using (just)
import Cubical.Data.Maybe as Maybe
open import FiniteSyntax using (fzero; fsuc)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalMetadataRenaming as Rename
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataTypingRenaming as MetaRename
import CombinatoryMetadataUniqueness as Unique
import CombinatoryMetadataCorrectness as Correct
import CombinatoryCanonicalInputs as N
import CombinatoryFamilyOpening as Family
import CombinatoryHereditary as H
import CombinatoryHereditaryViews as Views
import DependentStrongImages as Strong
import DependentCombinatoryReadback as ImageRead
import NativeTyping as Native
import NativeSubstitution as Sub
import NativeInversion as Inversion
import NativeConfluence as Confluence
import NativeRanks as Rank
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

private
  normal : {Δ : C.Context n} {t : T.Code n} (nt : Canon.Canonical Δ t) → Raw.Normal (Meta.read nt)
  normal nt = Strong.readback-normal (N.strong (Canon.normal nt))

  move : {Δ Θ : C.Context n} {t : T.Code n} → Δ ≡ Θ → Canon.Canonical Δ t → Canon.Canonical Θ t
  move {t = t} δ = subst (λ Δ → Canon.Canonical Δ t) δ

  move-read : {Δ Θ : C.Context n} {t : T.Code n} (δ : Δ ≡ Θ) (nt : Canon.Canonical Δ t)
    → Meta.read (move δ nt) ≡ Meta.read nt
  move-read {t = t} δ nt = sym (λ i → Meta.read (subst-filler (λ Δ → Canon.Canonical Δ t) δ nt i))

  move-proper : {Γ : Native.Context n} {Δ Θ : C.Context n} {t : T.Code n}
    (δ : Δ ≡ Θ) (nt : Canon.Canonical Δ t) → Meta.Proper Γ nt → Meta.Proper Γ (move δ nt)
  move-proper {Γ = Γ} {t = t} δ nt = transport
    (λ i → Meta.Proper Γ (subst-filler (λ Δ → Canon.Canonical Δ t) δ nt i))

opening-total : {Γ : Native.Context n} (Δ : C.Context n) (a b : Nat)
  (D : T.Code n) {E : T.Code n} (nD : Canon.Canonical Δ D) (nE : Canon.Canonical Δ E)
  → Meta.Proper Γ nD → Meta.Proper Γ nE
  → Native.Typ Γ (Meta.read nD) (Raw.U a)
  → Native.Typ Γ (Meta.read nE) (Raw.pi (Meta.read nD) (Raw.U b))
  → Correct.Evaluated (Native.extend Γ (Meta.read nD)) (Atom.extend Δ a D)
    (Family.open-family Δ a b D E) (Raw.app (Raw.shift (Meta.read nE)) (Raw.var fzero))
opening-total Δ a b D nD (Canon.universe i) pD pE hD hE =
  rec (Confluence.sort-not-pi (Inversion.universe-inversion hE))
opening-total {Γ = Γ} Δ a b D {E} nD nE@(Canon.neutral p) pD pE hD hE =
  Correct.evaluated (Family.neutral-body Δ a b D E) output proper computed forwards
  where
  Ψ = Atom.extend Δ a D
  Γ′ = Native.extend Γ (Meta.read nD)
  nD′ = Rename.weaken Δ a D nD
  nf = Rename.rename-neutral Δ Ψ fsuc (λ _ → refl) p
  nx = Canon.neutral (Canon.free fzero)
  output = Canon.neutral (Canon.application a zero (T.rename fsuc D) (T.universe b)
    nD′ (Canon.universe b) nf nx)
  dp = Rename.weaken-readback Δ a D nD
  ep = Rename.neutral-readback-renaming Δ Ψ fsuc (λ _ → refl) p
  hD′ : Native.Typ Γ′ (Meta.read nD′) (Raw.U a)
  hD′ = subst (λ t → Native.Typ Γ′ t (Raw.U a)) (sym dp) (Sub.weakening hD)
  hf : Native.Typ Γ′ (Meta.read (Canon.neutral nf)) (Raw.pi (Meta.read nD′) (Raw.U b))
  hf = subst2 (Native.Typ Γ′) (sym ep) (sym (cong (λ D → Raw.pi D (Raw.U b)) dp)) (Sub.weakening hE)
  hx : Native.Typ Γ′ (Raw.var fzero) (Meta.read nD′)
  hx = subst (Native.Typ Γ′ (Raw.var fzero)) (sym dp) (Native.lookup-var fzero)
  proper : Meta.Proper Γ′ output
  proper = hD′ , Native.universe b , hf , hx , MetaRename.weaken Δ a D (Meta.read nD) nD pD ,
    tt , MetaRename.weaken Δ a D (Meta.read nD) nE pE , tt
  computed = cong (Maybe.rec (just (Family.neutral-body Δ a b D E)) (λ view → just (H.Function.body view)))
    (N.neutral-function (Canon.neutral-normal p))
  forwards : Raw.Steps (Raw.app (Raw.shift (Meta.read nE)) (Raw.var fzero)) (Meta.read output)
  forwards = subst (Raw.Steps (Raw.app (Raw.shift (Meta.read nE)) (Raw.var fzero)))
    (sym (cong (λ t → Raw.app t (Raw.var fzero)) ep)) Raw.done
opening-total Δ a b D nD (Canon.product c d A body nA nb) pD pE hD hE with Inversion.pi-inversion hE
... | u , v , hA , hb , eq = rec (Confluence.sort-not-pi eq)
opening-total {Γ = Γ} Δ a b D nD nE@(Canon.function c A body nA nb) pD (hA , pA , pb) hD hE
  with Inversion.lam-inversion hE
... | u , V , hA₀ , hb , eq with Confluence.pi-injective eq
... | domain-equal , family-equal = Correct.evaluated body output proper computed forwards
  where
  de = Confluence.normal-beta-unique (normal nA) (normal nD) domain-equal
  code-path = Unique.unique refl nA nD pA pD de
  rank-path = Rank.sort-rank-unique hA (subst (λ t → Native.Typ Γ t (Raw.U a)) (sym de) hD)
  context-path = λ i → Atom.extend Δ (rank-path i) (code-path i)
  output = move context-path nb
  proper = move-proper context-path nb
    (subst (λ Ξ → Meta.Proper Ξ nb) (cong (Native.extend Γ) de) pb)
  computed = cong (Maybe.rec (just (Family.neutral-body Δ a b D (C.compile-fixed Δ c A body)))
      (λ view → just (H.Function.body view))) (Views.function-compile A.classifier-program Δ c A body)
  forwards : Raw.Steps (Raw.app (Raw.shift (Meta.read nE)) (Raw.var fzero)) (Meta.read output)
  forwards = subst (Raw.Steps _)
    (ImageRead.opening-identity (Meta.read nb) ∙ sym (move-read context-path nb)) (Raw.next Raw.beta Raw.done)

opening-typed : {Γ : Native.Context n} (Δ : C.Context n) (a b : Nat)
  (D : T.Code n) {E : T.Code n} (nD : Canon.Canonical Δ D) (nE : Canon.Canonical Δ E)
  (wf : Native.WellFormed Γ) (pD : Meta.Proper Γ nD) (pE : Meta.Proper Γ nE)
  (hD : Native.Typ Γ (Meta.read nD) (Raw.U a))
  (hE : Native.Typ Γ (Meta.read nE) (Raw.pi (Meta.read nD) (Raw.U b)))
  → Native.Typ (Native.extend Γ (Meta.read nD))
    (Meta.read (Correct.Evaluated.canonical (opening-total Δ a b D nD nE pD pE hD hE))) (Raw.U b)
opening-typed Δ a b D nD nE wf pD pE hD hE = Correct.typed (Native.wf-extend wf hD)
  (Native.application (Sub.weakening hE) (Native.lookup-var fzero)) (opening-total Δ a b D nD nE pD pE hD hE)
