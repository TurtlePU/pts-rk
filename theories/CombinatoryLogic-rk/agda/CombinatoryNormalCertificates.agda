{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalCertificates where

-- Deterministic reconstruction for the ACTUAL normal algebra's full records.
-- Runtime code comes from its independent binder-free operations; this pass
-- selects canonical grammar/metadata and original typing evidence from data.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just; nothing; ¬just≡nothing)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.Empty using (rec)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataWitnesses as Witness
import CombinatoryMetadataDecision as Metadata
import CombinatoryCanonicalDecision as Grammar
import CombinatoryNormalAlgebra as Normal
import NativeTyping as Native
import NativeBidirectional as Check
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

private
  force : {X : Set} (value : Maybe X) → Grammar.Succeeds value → X
  force (just x) known = x
  force nothing (x , e) = rec (¬just≡nothing (sym e))

  force-independent : {X : Set} (value : Maybe X) (p q : Grammar.Succeeds value)
    → force value p ≡ force value q
  force-independent (just x) p q = refl
  force-independent nothing (x , e) q = rec (¬just≡nothing (sym e))

  type-finish : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {t : T.Code n}
    → (p : Canon.Canonical Δ t) → Meta.Proper Γ p
    → Dec (Native.Typ Γ (Meta.read p) (Raw.U r)) → Maybe (Normal.TypeEvidence Γ Δ r t)
  type-finish p hp (yes sorted) = just (Normal.type-evidence p hp sorted)
  type-finish p hp (no bad) = nothing

  type-with : (Γ : Native.Context n) (Δ : C.Context n) (r : Nat) (t : T.Code n)
    → Dec (Native.WellFormed Γ) → Maybe (Metadata.Metadata Γ Δ t)
    → Maybe (Normal.TypeEvidence Γ Δ r t)
  type-with Γ Δ r t (no bad) metadata = nothing
  type-with Γ Δ r t (yes wf) nothing = nothing
  type-with Γ Δ r t (yes wf) (just (p , hp)) = type-finish p hp (Check.check wf (Meta.read p) (Raw.U r))

check-type : (Γ : Native.Context n) (Δ : C.Context n) (r : Nat) (t : T.Code n)
  → Maybe (Normal.TypeEvidence Γ Δ r t)
check-type Γ Δ r t = type-with Γ Δ r t (Check.wellformed? Γ) (Metadata.check Γ Δ t)

private
  type-finish-complete : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {t : T.Code n}
    (p : Canon.Canonical Δ t) (hp : Meta.Proper Γ p) (d : Dec (Native.Typ Γ (Meta.read p) (Raw.U r)))
    → Native.Typ Γ (Meta.read p) (Raw.U r) → Grammar.Succeeds (type-finish p hp d)
  type-finish-complete p hp (yes sorted) known = Normal.type-evidence p hp sorted , refl
  type-finish-complete p hp (no bad) known = rec (bad known)

  type-with-complete : (Γ : Native.Context n) (Δ : C.Context n) (r : Nat) (t : T.Code n)
    (dwf : Dec (Native.WellFormed Γ)) (metadata : Maybe (Metadata.Metadata Γ Δ t))
    → Native.WellFormed Γ → Grammar.Succeeds metadata
    → (∀ (p : Canon.Canonical Δ t) → Native.Typ Γ (Meta.read p) (Raw.U r))
    → Grammar.Succeeds (type-with Γ Δ r t dwf metadata)
  type-with-complete Γ Δ r t (no bad) metadata wf success sorted = rec (bad wf)
  type-with-complete Γ Δ r t (yes wf) nothing known (p , e) sorted = rec (¬just≡nothing (sym e))
  type-with-complete Γ Δ r t (yes wf) (just (p , hp)) known success sorted =
    type-finish-complete p hp (Check.check wf (Meta.read p) (Raw.U r)) (sorted p)

complete-type : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {t : T.Code n}
  → Native.WellFormed Γ → Normal.TypeEvidence Γ Δ r t → Grammar.Succeeds (check-type Γ Δ r t)
complete-type {Γ = Γ} {Δ} {r} {t} wf e = type-with-complete Γ Δ r t
  (Check.wellformed? Γ) (Metadata.check Γ Δ t) wf
  (Metadata.complete wf (Normal.TypeEvidence.canonical e) (Normal.TypeEvidence.proper e))
  (λ p → subst (λ v → Native.Typ Γ v (Raw.U r))
    (Witness.same-read (Normal.TypeEvidence.canonical e) p refl) (Normal.TypeEvidence.sorted e))

repack-type : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
  → Native.WellFormed Γ → Normal.Type Γ Δ r → Normal.Type Γ Δ r
repack-type {Γ = Γ} {Δ} {r} wf A = Normal.normal-type (Normal.Type.code A)
  (force (check-type Γ Δ r (Normal.Type.code A)) (complete-type wf (Normal.Type.evidence A)))

type-code : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
  (wf : Native.WellFormed Γ) (A : Normal.Type Γ Δ r)
  → Normal.Type.code (repack-type wf A) ≡ Normal.Type.code A
type-code wf A = refl

type-history : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {t : T.Code n}
  (wf wf′ : Native.WellFormed Γ) (p q : Normal.TypeEvidence Γ Δ r t)
  → repack-type wf (Normal.normal-type t p) ≡ repack-type wf′ (Normal.normal-type t q)
type-history {Γ = Γ} {Δ} {r} {t} wf wf′ p q = cong (Normal.normal-type t)
  (force-independent (check-type Γ Δ r t) (complete-type wf p) (complete-type wf′ q))

type-read : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
  (wf : Native.WellFormed Γ) (A : Normal.Type Γ Δ r)
  → Normal.read-type A ≡ Normal.read-type (repack-type wf A)
type-read wf A = Witness.same-read (Normal.TypeEvidence.canonical (Normal.Type.evidence A))
  (Normal.TypeEvidence.canonical (Normal.Type.evidence (repack-type wf A))) refl

private
  term-finish : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
    (A : Normal.Type Γ Δ r) {t : T.Code n}
    → (p : Canon.Canonical Δ t) → Meta.Proper Γ p
    → Dec (Native.Typ Γ (Meta.read p) (Normal.read-type A)) → Maybe (Normal.TermEvidence A t)
  term-finish A p hp (yes typed) = just (Normal.term-evidence p hp typed)
  term-finish A p hp (no bad) = nothing

  term-with : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
    (A : Normal.Type Γ Δ r) (t : T.Code n)
    → Dec (Native.WellFormed Γ) → Maybe (Metadata.Metadata Γ Δ t)
    → Maybe (Normal.TermEvidence A t)
  term-with A t (no bad) metadata = nothing
  term-with A t (yes wf) nothing = nothing
  term-with A t (yes wf) (just (p , hp)) = term-finish A p hp (Check.check wf (Meta.read p) (Normal.read-type A))

check-term : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
  (A : Normal.Type Γ Δ r) (t : T.Code n) → Maybe (Normal.TermEvidence A t)
check-term {Γ = Γ} {Δ} A t = term-with A t (Check.wellformed? Γ) (Metadata.check Γ Δ t)

private
  term-finish-complete : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
    (A : Normal.Type Γ Δ r) {t : T.Code n}
    (p : Canon.Canonical Δ t) (hp : Meta.Proper Γ p) (d : Dec (Native.Typ Γ (Meta.read p) (Normal.read-type A)))
    → Native.Typ Γ (Meta.read p) (Normal.read-type A) → Grammar.Succeeds (term-finish A p hp d)
  term-finish-complete A p hp (yes typed) known = Normal.term-evidence p hp typed , refl
  term-finish-complete A p hp (no bad) known = rec (bad known)

  term-with-complete : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
    (A : Normal.Type Γ Δ r) (t : T.Code n)
    (dwf : Dec (Native.WellFormed Γ)) (metadata : Maybe (Metadata.Metadata Γ Δ t))
    → Native.WellFormed Γ → Grammar.Succeeds metadata
    → (∀ (p : Canon.Canonical Δ t) → Native.Typ Γ (Meta.read p) (Normal.read-type A))
    → Grammar.Succeeds (term-with A t dwf metadata)
  term-with-complete A t (no bad) metadata wf success typed = rec (bad wf)
  term-with-complete A t (yes wf) nothing known (p , e) typed = rec (¬just≡nothing (sym e))
  term-with-complete A t (yes wf) (just (p , hp)) known success typed =
    term-finish-complete A p hp (Check.check wf (Meta.read p) (Normal.read-type A)) (typed p)

complete-term : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat}
  {A : Normal.Type Γ Δ r} {t : T.Code n}
  → Native.WellFormed Γ → Normal.TermEvidence A t → Grammar.Succeeds (check-term A t)
complete-term {Γ = Γ} {Δ} {A = A} {t} wf e = term-with-complete A t
  (Check.wellformed? Γ) (Metadata.check Γ Δ t) wf
  (Metadata.complete wf (Normal.TermEvidence.canonical e) (Normal.TermEvidence.proper e))
  (λ p → subst (λ v → Native.Typ Γ v (Normal.read-type A))
    (Witness.same-read (Normal.TermEvidence.canonical e) p refl) (Normal.TermEvidence.typed e))

repack-at : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {A : Normal.Type Γ Δ r}
  → Native.WellFormed Γ → Normal.Term A → Normal.Term A
repack-at {A = A} wf t = Normal.normal-term (Normal.Term.code t)
  (force (check-term A (Normal.Term.code t)) (complete-term wf (Normal.Term.evidence t)))

at-history : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {A : Normal.Type Γ Δ r} {t : T.Code n}
  (wf wf′ : Native.WellFormed Γ) (p q : Normal.TermEvidence A t)
  → repack-at wf (Normal.normal-term t p) ≡ repack-at wf′ (Normal.normal-term t q)
at-history {A = A} {t} wf wf′ p q = cong (Normal.normal-term t)
  (force-independent (check-term A t) (complete-term wf p) (complete-term wf′ q))

private
  change-type : {Γ : Native.Context n} {Δ : C.Context n} {r s : Nat}
    {A : Normal.Type Γ Δ r} {B : Normal.Type Γ Δ s} {t : T.Code n}
    → Normal.read-type A ≡ Normal.read-type B → Normal.TermEvidence A t → Normal.TermEvidence B t
  change-type {Γ = Γ} e p = Normal.term-evidence (Normal.TermEvidence.canonical p)
    (Normal.TermEvidence.proper p) (subst (Native.Typ Γ (Meta.read (Normal.TermEvidence.canonical p))) e (Normal.TermEvidence.typed p))

repack-term : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {A : Normal.Type Γ Δ r}
  (wf : Native.WellFormed Γ) → Normal.Term A → Normal.Term (repack-type wf A)
repack-term {A = A} wf t = repack-at wf (Normal.normal-term (Normal.Term.code t)
  (change-type (type-read wf A) (Normal.Term.evidence t)))

term-code : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {A : Normal.Type Γ Δ r}
  (wf : Native.WellFormed Γ) (t : Normal.Term A)
  → Normal.Term.code (repack-term wf t) ≡ Normal.Term.code t
term-code wf t = refl

term-read : {Γ : Native.Context n} {Δ : C.Context n} {r : Nat} {A : Normal.Type Γ Δ r}
  (wf : Native.WellFormed Γ) (t : Normal.Term A)
  → Normal.read-term t ≡ Normal.read-term (repack-term wf t)
term-read wf t = Witness.same-read (Normal.TermEvidence.canonical (Normal.Term.evidence t))
  (Normal.TermEvidence.canonical (Normal.Term.evidence (repack-term wf t))) refl
