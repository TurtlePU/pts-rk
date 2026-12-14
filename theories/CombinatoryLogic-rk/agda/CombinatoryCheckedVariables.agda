{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedVariables where

-- A canonical telescope already contains the exact classifier data for
-- every variable. Lookup reconstructs original evidence, never classifier
-- programs or ranks from a typing derivation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
open import Cubical.Data.Unit using (tt)
open import CombinatoryCheckedNormal
import CombinatoryNormalContexts as Context
import CombinatoryNormalAlgebra as N
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalMetadataRenaming as Rename
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataTypingRenaming as MetaRename
import CombinatoryMetadataWitnesses as Witness
import CombinatoryAnnotatedCode as A
import CatalogueStages as Stage
import NativeTyping as Native
import NativeSubstitution as NativeSub
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n r s : Nat

private
  weaken : (Γ : Context.Telescope n) (r : Nat) (D : T.Code n) {s : Nat} {V : T.Code n}
    → N.TypeEvidence (Context.decode Γ) (Context.declarations Γ) s V
    → N.TypeEvidence (Context.decode (Context.extend Γ r D))
        (Context.declarations (Context.extend Γ r D)) s (T.rename fsuc V)
  weaken Γ r D e = N.type-evidence
    (Rename.weaken (Context.declarations Γ) r D (N.TypeEvidence.canonical e))
    (MetaRename.weaken (Context.declarations Γ) r D (Context.read-code D)
      (N.TypeEvidence.canonical e) (N.TypeEvidence.proper e))
    (subst (λ t → Native.Typ (Context.decode (Context.extend Γ r D)) t (Raw.U _))
      (sym (Rename.weaken-readback (Context.declarations Γ) r D (N.TypeEvidence.canonical e)))
      (NativeSub.weakening (N.TypeEvidence.sorted e)))

  record Entry (Γ : Context.Telescope n) (i : Fin n) : Set where
    constructor entry
    field
      evidence : N.TypeEvidence (Context.decode Γ) (Context.declarations Γ)
        (fst (Context.declarations Γ i)) (snd (Context.declarations Γ i))
      agrees : Meta.read (N.TypeEvidence.canonical evidence) ≡ Native.lookup (Context.decode Γ) i

  lookup : (Γ : Context.Telescope n) → Context.Evidence Γ → (i : Fin n) → Entry Γ i
  lookup Context.empty e ()
  lookup (Context.extend Γ r D) (e , p) i = Stage.fin-cases
    (Entry (Context.extend Γ r D)) i
    (entry (weaken Γ r D p)
      (Rename.weaken-readback (Context.declarations Γ) r D (N.TypeEvidence.canonical p)
        ∙ cong Raw.shift (sym (Context.read-code-correct (N.TypeEvidence.canonical p)))))
    (λ j → let old = lookup Γ e j in entry (weaken Γ r D (Entry.evidence old))
      (Rename.weaken-readback (Context.declarations Γ) r D (N.TypeEvidence.canonical (Entry.evidence old))
        ∙ cong Raw.shift (Entry.agrees old)))

declaration-evidence : (Γ : Con n) (i : Fin n)
  → N.TypeEvidence (native Γ) (scope Γ) (fst (scope Γ i)) (snd (scope Γ i))
declaration-evidence Γ i = Entry.evidence (lookup (Con.telescope Γ) (context-evidence Γ) i)

declaration-read : (Γ : Con n) (i : Fin n)
  → Meta.read (N.TypeEvidence.canonical (declaration-evidence Γ i)) ≡ Native.lookup (native Γ) i
declaration-read Γ i = Entry.agrees (lookup (Con.telescope Γ) (context-evidence Γ) i)

declaration-typed : (Γ : Con n) (i : Fin n)
  → Native.Typ (native Γ) (Raw.var i) (Meta.read (N.TypeEvidence.canonical (declaration-evidence Γ i)))
declaration-typed Γ i = subst (Native.Typ (native Γ) (Raw.var i))
  (sym (declaration-read Γ i)) (Native.lookup-var i)

variable-type : (Γ : Con n) (i : Fin n) → Ty Γ (fst (scope Γ i))
variable-type Γ i = from-type {Γ = Γ} (N.normal-type (snd (scope Γ i)) (declaration-evidence Γ i))

variable-term : (Γ : Con n) (i : Fin n) → Tm (variable-type Γ i)
variable-term Γ i = from-term {Γ = Γ} {A = variable-type Γ i}
  (N.normal-term (T.var i) (N.term-evidence (Canon.neutral (Canon.free i)) tt
    (subst (Native.Typ (native Γ) (Raw.var i))
      (Witness.same-read (N.TypeEvidence.canonical (declaration-evidence Γ i))
        (N.TypeEvidence.canonical (type-evidence (variable-type Γ i))) refl)
      (declaration-typed Γ i))))

variable-code : (Γ : Con n) (i : Fin n) → Tm.code (variable-term Γ i) ≡ T.var i
variable-code Γ i = refl

variable-type-code : (Γ : Con n) (i : Fin n) → Ty.code (variable-type Γ i) ≡ snd (scope Γ i)
variable-type-code Γ i = refl
