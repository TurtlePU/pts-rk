{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalContexts where

-- Public context data determines both compiler declarations and native
-- certificate indices. Neither is read from a chosen typing derivation.
-- Native readback is used only to state/check the original typing evidence.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just; nothing; ¬just≡nothing)
import Cubical.Data.Maybe as Maybe
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (rec)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
open import CombinatoryNormalContextData public using (Telescope; empty; extend; declarations)
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryCanonicalParser as Parser
import CombinatoryCanonicalDecision as Grammar
import CombinatoryNormalAlgebra as Normal
import CombinatoryNormalCertificates as Cert
import NativeTyping as Native
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n r : Nat

read-code : T.Code n → Native.Term n
read-code t = Maybe.rec (Raw.U 0) (λ u → u) (Parser.parse t)

read-code-correct : {Δ : C.Context n} {t : T.Code n} (p : Canon.Canonical Δ t)
  → read-code t ≡ Meta.read p
read-code-correct p = cong (Maybe.rec (Raw.U 0) (λ u → u)) (Parser.correct (Canon.normal p))

decode : Telescope n → Native.Context n
decode empty = Native.empty
decode (extend Γ r D) = Native.extend (decode Γ) (read-code D)

Evidence : Telescope n → Set
Evidence empty = Unit
Evidence (extend Γ r D) = Evidence Γ × Normal.TypeEvidence (decode Γ) (declarations Γ) r D

wellformed : {Γ : Telescope n} → Evidence Γ → Native.WellFormed (decode Γ)
wellformed {Γ = empty} e = Native.wf-empty
wellformed {Γ = extend Γ r D} (e , p) = Native.wf-extend (wellformed e)
  (subst (λ t → Native.Typ (decode Γ) t (Raw.U r))
    (sym (read-code-correct (Normal.TypeEvidence.canonical p))) (Normal.TypeEvidence.sorted p))

private
  join : {X Y : Set} → Maybe X → Maybe Y → Maybe (X × Y)
  join nothing y = nothing
  join (just x) nothing = nothing
  join (just x) (just y) = just (x , y)

check : (Γ : Telescope n) → Maybe (Evidence Γ)
check empty = just tt
check (extend Γ r D) = join (check Γ) (Cert.check-type (decode Γ) (declarations Γ) r D)

complete : {Γ : Telescope n} → Evidence Γ → Grammar.Succeeds (check Γ)
complete {Γ = empty} e = tt , refl
complete {Γ = extend Γ r D} (e , p) with complete e | Cert.complete-type (wellformed e) p
... | e′ , ce | p′ , cp = (e′ , p′) , cong₂ join ce cp

private
  force : {X : Set} (value : Maybe X) → Grammar.Succeeds value → X
  force (just x) known = x
  force nothing (x , e) = rec (¬just≡nothing (sym e))
  force-independent : {X : Set} (value : Maybe X) (p q : Grammar.Succeeds value)
    → force value p ≡ force value q
  force-independent (just x) p q = refl
  force-independent nothing (x , e) q = rec (¬just≡nothing (sym e))

record Context (n : Nat) : Set where
  constructor context
  field
    telescope : Telescope n
    evidence : Evidence telescope

reconstruct : (Γ : Telescope n) → Evidence Γ → Context n
reconstruct Γ e = context Γ (force (check Γ) (complete e))

history-independent : (Γ : Telescope n) (p q : Evidence Γ)
  → reconstruct Γ p ≡ reconstruct Γ q
history-independent Γ p q = cong (context Γ) (force-independent (check Γ) (complete p) (complete q))

native : Context n → Native.Context n
native Γ = decode (Context.telescope Γ)
scope : Context n → C.Context n
scope Γ = declarations (Context.telescope Γ)

Ty : Context n → Nat → Set
Ty Γ r = Normal.Type (native Γ) (scope Γ) r
Tm : (Γ : Context n) → Ty Γ r → Set
Tm Γ A = Normal.Term A

empty-context : Context zero
empty-context = context empty tt

extension : (Γ : Context n) → Ty Γ r → Context (suc n)
extension {r = r} Γ A = reconstruct (extend (Context.telescope Γ) r (Normal.Type.code A))
  (Context.evidence Γ , Normal.Type.evidence A)

extension-native : (Γ : Context n) (A : Ty Γ r)
  → native (extension Γ A) ≡ Normal.native-extension A
extension-native Γ A = cong (Native.extend (native Γ))
  (read-code-correct (Normal.TypeEvidence.canonical (Normal.Type.evidence A)))

extension-scope : (Γ : Context n) (A : Ty Γ r)
  → scope (extension Γ A) ≡ Normal.code-extension A
extension-scope Γ A = refl

valid : (Γ : Context n) → Native.WellFormed (native Γ)
valid Γ = wellformed (Context.evidence Γ)
