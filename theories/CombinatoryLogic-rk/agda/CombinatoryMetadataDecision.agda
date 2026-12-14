{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataDecision where

-- Original Typ checks certify the deterministically reconstructed metadata
-- witness. This is an explicit certificate pass over final canonical data,
-- separate from the direct binder-free computational operations.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just; nothing; ¬just≡nothing)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty using (rec)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryCanonicalDecision as Grammar
import CombinatoryMetadataWitnesses as Witness
import NativeTyping as Native
import NativeBidirectional as Check
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

private
  infixr 4 _×?_
  _×?_ : {X Y : Set} → Dec X → Dec Y → Dec (X × Y)
  yes p ×? yes q = yes (p , q)
  yes p ×? no bad = no (λ z → bad (snd z))
  no bad ×? q = no (λ z → bad (fst z))

mutual
  proper? : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
    → Native.WellFormed Γ → (p : Canon.Canonical Δ t) → Dec (Meta.Proper Γ p)
  proper? wf (Canon.universe i) = yes tt
  proper? wf (Canon.neutral p) = neutral-proper? wf p
  proper? wf (Canon.function a D body nD nb) with Check.check wf (Meta.read nD) (Raw.U a)
  ... | no bad = no (λ p → bad (fst p))
  ... | yes hD = yes hD ×? proper? wf nD ×? proper? (Native.wf-extend wf hD) nb
  proper? wf (Canon.product a b D body nD nb) with Check.check wf (Meta.read nD) (Raw.U a)
  ... | no bad = no (λ p → bad (fst p))
  ... | yes hD = yes hD ×? Check.check (Native.wf-extend wf hD) (Meta.read nb) (Raw.U b)
    ×? proper? wf nD ×? proper? (Native.wf-extend wf hD) nb

  neutral-proper? : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
    → Native.WellFormed Γ → (p : Canon.Neutral Δ t) → Dec (Meta.ProperNeutral Γ p)
  neutral-proper? wf (Canon.free i) = yes tt
  neutral-proper? wf (Canon.application a b D body nD nb nf nx) with Check.check wf (Meta.read nD) (Raw.U a)
  ... | no bad = no (λ p → bad (fst p))
  ... | yes hD = yes hD ×? Check.check (Native.wf-extend wf hD) (Meta.read nb) (Raw.U b)
    ×? Check.check wf (Meta.read (Canon.neutral nf)) (Raw.pi (Meta.read nD) (Meta.read nb))
    ×? Check.check wf (Meta.read nx) (Meta.read nD)
    ×? proper? wf nD ×? proper? (Native.wf-extend wf hD) nb ×? neutral-proper? wf nf ×? proper? wf nx

Metadata : Native.Context n → C.Context n → T.Code n → Set
Metadata Γ Δ t = Σ (Canon.Canonical Δ t) (Meta.Proper Γ)

private
  finish : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
    → (p : Canon.Canonical Δ t) → Dec (Meta.Proper Γ p) → Maybe (Metadata Γ Δ t)
  finish p (yes hp) = just (p , hp)
  finish p (no bad) = nothing

  check-with : (Γ : Native.Context n) (Δ : C.Context n) (t : T.Code n)
    → Dec (Native.WellFormed Γ) → Maybe (Canon.Canonical Δ t) → Maybe (Metadata Γ Δ t)
  check-with Γ Δ t (no bad) candidate = nothing
  check-with Γ Δ t (yes wf) nothing = nothing
  check-with Γ Δ t (yes wf) (just p) = finish p (proper? wf p)

check : (Γ : Native.Context n) (Δ : C.Context n) (t : T.Code n) → Maybe (Metadata Γ Δ t)
check Γ Δ t = check-with Γ Δ t (Check.wellformed? Γ) (Grammar.check Δ t)

private
  finish-complete : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
    (p : Canon.Canonical Δ t) (d : Dec (Meta.Proper Γ p)) → Meta.Proper Γ p → Grammar.Succeeds (finish p d)
  finish-complete p (yes hp) known = (p , hp) , refl
  finish-complete p (no bad) known = rec (bad known)

  complete-with : (Γ : Native.Context n) (Δ : C.Context n) (t : T.Code n)
    (dwf : Dec (Native.WellFormed Γ)) (candidate : Maybe (Canon.Canonical Δ t))
    → Native.WellFormed Γ → Grammar.Succeeds candidate
    → (∀ (p : Canon.Canonical Δ t) → Meta.Proper Γ p) → Grammar.Succeeds (check-with Γ Δ t dwf candidate)
  complete-with Γ Δ t (no bad) candidate wf success proper = rec (bad wf)
  complete-with Γ Δ t (yes wf) nothing known (p , e) proper = rec (¬just≡nothing (sym e))
  complete-with Γ Δ t (yes wf) (just p) known success proper = finish-complete p (proper? wf p) (proper p)

complete : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
  → Native.WellFormed Γ → (p : Canon.Canonical Δ t) → Meta.Proper Γ p → Grammar.Succeeds (check Γ Δ t)
complete {Γ = Γ} {Δ} {t} wf p hp = complete-with Γ Δ t (Check.wellformed? Γ) (Grammar.check Δ t)
  wf (Grammar.complete p) (λ q → Witness.proper p q refl hp)

private
  force : {X : Set} (value : Maybe X) → Grammar.Succeeds value → X
  force (just x) known = x
  force nothing (x , e) = rec (¬just≡nothing (sym e))

  force-independent : {X : Set} (value : Maybe X) (p q : Grammar.Succeeds value)
    → force value p ≡ force value q
  force-independent (just x) p q = refl
  force-independent nothing (x , e) q = rec (¬just≡nothing (sym e))

reconstruct : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
  → Native.WellFormed Γ → (p : Canon.Canonical Δ t) → Meta.Proper Γ p → Metadata Γ Δ t
reconstruct {Γ = Γ} {Δ} {t} wf p hp = force (check Γ Δ t) (complete wf p hp)

history-independent : {Γ : Native.Context n} {Δ : C.Context n} {t : T.Code n}
  (wf wf′ : Native.WellFormed Γ) (p q : Canon.Canonical Δ t) (hp : Meta.Proper Γ p) (hq : Meta.Proper Γ q)
  → reconstruct wf p hp ≡ reconstruct wf′ q hq
history-independent {Γ = Γ} {Δ} {t} wf wf′ p q hp hq =
  force-independent (check Γ Δ t) (complete wf p hp) (complete wf′ q hq)
