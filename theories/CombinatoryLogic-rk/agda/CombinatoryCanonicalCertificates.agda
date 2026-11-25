{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalCertificates where

-- Reconstruct original typing certificates from canonical DATA only. This
-- auxiliary proof layer uses the existing original checker after parsing;
-- it is not the binder-free normalizer or a replacement typing relation.
open import PTSPrelude
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Empty using (⊥; rec)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import CombinatoryAnnotatedCode as A
import CombinatoryInferredResult as Infer
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalReadback as Read
import CombinatoryCanonicalParser as Parser
import NativeTyping as Native
import NativeBidirectional as Check
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

Judgment : Native.Context n → Maybe (Native.Term n) → Maybe (Native.Term n) → Nat → Set
Judgment Γ (just t) (just A) r = Native.WellFormed Γ × Native.Typ Γ t A × Native.Typ Γ A (Raw.U r)
Judgment Γ nothing A r = ⊥
Judgment Γ (just t) nothing r = ⊥

Typing : Native.Context n → Infer.Inferred n → Set
Typing Γ v = Judgment Γ (Parser.parse (Infer.Inferred.term v)) (Parser.parse (Infer.Inferred.type v)) (Infer.Inferred.rank v)

judge : (Γ : Native.Context n) (t A : Maybe (Native.Term n)) (r : Nat) → Dec (Judgment Γ t A r)
judge Γ nothing A r = no (λ p → p)
judge Γ (just t) nothing r = no (λ p → p)
judge Γ (just t) (just A) r with Check.wellformed? Γ
... | no bad = no (λ p → bad (fst p))
... | yes wf with Check.check wf t A
... | no bad = no (λ p → bad (fst (snd p)))
... | yes pt with Check.check wf A (Raw.U r)
... | no bad = no (λ p → bad (snd (snd p)))
... | yes pA = yes (wf , pt , pA)

decide : (Γ : Native.Context n) (v : Infer.Inferred n) → Dec (Typing Γ v)
decide Γ v = judge Γ (Parser.parse (Infer.Inferred.term v)) (Parser.parse (Infer.Inferred.type v)) (Infer.Inferred.rank v)

record Certified (Γ : Native.Context n) : Set where
  constructor certified
  field
    inferred : Infer.Inferred n
    original-typing : Typing Γ inferred

private
  choose : (Γ : Native.Context n) (v : Infer.Inferred n) → Dec (Typing Γ v) → Maybe (Certified Γ)
  choose Γ v (yes p) = just (certified v p)
  choose Γ v (no bad) = nothing

reconstruct : (Γ : Native.Context n) → Infer.Inferred n → Maybe (Certified Γ)
reconstruct Γ v = choose Γ v (decide Γ v)

from-original : {Γ : Native.Context n} {t A : T.Code n} {r : Nat}
  (nt : N.Normal t) (nA : N.Normal A) → Native.WellFormed Γ
  → Native.Typ Γ (Read.read nt) (Read.read nA)
  → Native.Typ Γ (Read.read nA) (Raw.U r)
  → Typing Γ (Infer.inferred t A r)
from-original {Γ = Γ} {r = r} nt nA wf pt pA = transport
  (λ i → Judgment Γ (sym (Parser.correct nt) i) (sym (Parser.correct nA) i) r)
  (wf , pt , pA)

private
  choose-complete : (Γ : Native.Context n) (v : Infer.Inferred n) (d : Dec (Typing Γ v))
    → Typing Γ v → Σ (Certified Γ) (λ result → choose Γ v d ≡ just result)
  choose-complete Γ v (yes p) known = certified v p , refl
  choose-complete Γ v (no bad) known = rec (bad known)

complete : (Γ : Native.Context n) (v : Infer.Inferred n) → Typing Γ v
  → Σ (Certified Γ) (λ result → reconstruct Γ v ≡ just result)
complete Γ v = choose-complete Γ v (decide Γ v)

-- Equality is of the WHOLE returned value, including the new original Typ
-- evidence. The executable function has no previous proof argument.
canonical-record : (Γ : Native.Context n) {v w : Infer.Inferred n}
  → v ≡ w → reconstruct Γ v ≡ reconstruct Γ w
canonical-record Γ = cong (reconstruct Γ)

private
  certify-with : (Γ : Native.Context n) (v : Infer.Inferred n) → Dec (Typing Γ v) → Typing Γ v → Certified Γ
  certify-with Γ v (yes p) known = certified v p
  certify-with Γ v (no bad) known = rec (bad known)

  data-with : (Γ : Native.Context n) (v : Infer.Inferred n) (d : Dec (Typing Γ v)) (known : Typing Γ v)
    → Certified.inferred (certify-with Γ v d known) ≡ v
  data-with Γ v (yes p) known = refl
  data-with Γ v (no bad) known = rec (bad known)

  history-with : (Γ : Native.Context n) (v : Infer.Inferred n) (d : Dec (Typing Γ v)) (p q : Typing Γ v)
    → certify-with Γ v d p ≡ certify-with Γ v d q
  history-with Γ v (yes p) known₁ known₂ = refl
  history-with Γ v (no bad) known₁ known₂ = rec (bad known₁)

-- Total certificate reconstruction on known valid inputs. The previous proof
-- is used solely to exclude rejection; every accepted proof field is rebuilt.
certify : (Γ : Native.Context n) (v : Infer.Inferred n) → Typing Γ v → Certified Γ
certify Γ v = certify-with Γ v (decide Γ v)

data-exact : (Γ : Native.Context n) (v : Infer.Inferred n) (known : Typing Γ v)
  → Certified.inferred (certify Γ v known) ≡ v
data-exact Γ v = data-with Γ v (decide Γ v)

history-independent : (Γ : Native.Context n) (v : Infer.Inferred n) (p q : Typing Γ v)
  → certify Γ v p ≡ certify Γ v q
history-independent Γ v = history-with Γ v (decide Γ v)

open import Cubical.Foundations.Prelude using (subst-filler)

certify-path : (Γ : Native.Context n) {v w : Infer.Inferred n}
  (e : v ≡ w) (p : Typing Γ v) (q : Typing Γ w)
  → certify Γ v p ≡ certify Γ w q
certify-path Γ {w = w} e p q =
  (λ i → certify Γ (e i) (subst-filler (Typing Γ) e p i))
  ∙ history-independent Γ w (subst (Typing Γ) e p) q
