{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedExpansionInputs where

-- A second proved projection retains the finite substitution tail. This is
-- stronger than ordinary pointwise typing: empty target environments really
-- map every out-of-range entry to U0, so delayed finite identity composes.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import FiniteSyntax using (fzero; fsuc)
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryDataTree as D
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as Lists
import CombinatoryBoundedContexts as B
import CombinatoryRawExpansionSemantics as Loose
import CombinatoryRawCertificateSoundness as Sound
import ChurchRuleSyntax as Rule
import ChurchRuleSemantics as Model
import CombinatoryHeadRules as Heads
import CombinatoryExpansionRules as Expansion
import CombinatoryIntrinsicRules as Intrinsic
import CombinatoryIntrinsicEqualityRules as Equality
import CombinatoryDelayedPointRules as Points
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedLawRules as Laws
import CombinatoryDelayedFormationRules as Formation
open import CombinatoryImageRules using (lookup)
open import CombinatoryRawExpansionData
open Loose using (n25)
private variable n : Nat

Valid : E.Context n → Environment n → A.Terms → Set
Valid Γ ν A.nil = ∀ i → ν i ≡ R.U zero
Valid Γ ν (A.cons A c) = Valid Γ (λ i → ν (suc i)) c × E.Typing Γ (ν zero) (read (λ i → ν (suc i)) A)

to-entries : (c : B.Context) (Γ : E.Context n) (ν : Environment n)
  → B.Valid Γ ν c → Valid Γ ν (B.entries c)
to-entries B.empty Γ ν v = v
to-entries (B.extend c r A) Γ ν (v , p) = to-entries c Γ (λ i → ν (suc i)) v , p
from-entries : (c : B.Context) (Γ : E.Context n) (ν : Environment n)
  → Valid Γ ν (B.entries c) → B.Valid Γ ν c
from-entries B.empty Γ ν v = v
from-entries (B.extend c r A) Γ ν (v , p) = from-entries c Γ (λ i → ν (suc i)) v , p

forget : (g : D.Tree) (Γ : E.Context n) (ν : Environment n)
  → Valid Γ ν (A.raw-list g) → Loose.Valid Γ ν g
forget D.leaf Γ ν v = tt
forget (D.node A g) Γ ν (v , p) = p , forget g Γ (λ i → ν (suc i)) v

meaning : Nat → D.Tree → Set
meaning n25 (D.node g (f2 d ts)) = ∀ {n} (Γ : E.Context n) (ν : Environment n)
  → Valid Γ ν (A.raw-list g) → Valid Γ (λ i → read ν (tuple ts i)) (A.raw-list d)
meaning _ _ = Unit
Semantic : D.Tree → Set
Semantic D.leaf = Unit
Semantic (D.node h fields) = meaning (number h) fields

empty : Model.ProofAction Semantic Formation.rules (lookup Expansion.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))
empty σ ds ps Γ ν v i = refl

extend : Model.ProofAction Semantic Formation.rules (lookup Expansion.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))
extend σ ds ps Γ ν v = ps fzero Γ ν v ,
  subst (E.Typing Γ (Loose.expand ν (σ (fsuc (fsuc (fsuc (fsuc fzero)))))))
    (sym (cong (read ν) (Model.interpret Sound.model (ds (fsuc fzero))))
      ∙ read-replacement ν (tuple (σ (fsuc (fsuc fzero)))) (decode (σ (fsuc (fsuc (fsuc fzero))))))
    (Model.interpret Sound.model (ds (fsuc (fsuc fzero))) Γ ν (forget (σ fzero) Γ ν v))

head-methods : Model.ProofMethods Semantic Formation.rules Heads.schemas
head-methods = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

expansion-new : Model.ProofMethods Semantic Formation.rules Expansion.new-schemas
expansion-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , empty , extend , tt

expansion-methods : Model.ProofMethods Semantic Formation.rules Expansion.schemas
expansion-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Heads.schemas} {ss = Expansion.new-schemas} head-methods expansion-new

intrinsic-new : Model.ProofMethods Semantic Formation.rules Intrinsic.new-schemas
intrinsic-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

intrinsic-methods : Model.ProofMethods Semantic Formation.rules Intrinsic.schemas
intrinsic-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Expansion.schemas} {ss = Intrinsic.new-schemas} expansion-methods intrinsic-new

equality-new : Model.ProofMethods Semantic Formation.rules Equality.new-schemas
equality-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

equality-methods : Model.ProofMethods Semantic Formation.rules Equality.schemas
equality-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Intrinsic.schemas} {ss = Equality.new-schemas} intrinsic-methods equality-new

points-new : Model.ProofMethods Semantic Formation.rules Points.new-schemas
points-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

points-methods : Model.ProofMethods Semantic Formation.rules Points.schemas
points-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Equality.schemas} {ss = Points.new-schemas} equality-methods points-new

representation-new : Model.ProofMethods Semantic Formation.rules Representation.new-schemas
representation-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

representation-methods : Model.ProofMethods Semantic Formation.rules Representation.schemas
representation-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Points.schemas} {ss = Representation.new-schemas} points-methods representation-new

laws-new : Model.ProofMethods Semantic Formation.rules Laws.new-schemas
laws-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

laws-methods : Model.ProofMethods Semantic Formation.rules Laws.schemas
laws-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Representation.schemas} {ss = Laws.new-schemas} representation-methods laws-new

formation-new : Model.ProofMethods Semantic Formation.rules Formation.new-schemas
formation-new = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

formation-methods : Model.ProofMethods Semantic Formation.rules Formation.schemas
formation-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Laws.schemas} {ss = Formation.new-schemas} laws-methods formation-new

model : Model.ProofModel Semantic Formation.rules
model = Model.from-proof-methods {P = Semantic} {rs = Formation.schemas} formation-methods

typed-sub : ∀ {g d ts} → Rule.Derivation Formation.rules (D.tag 25 (D.field3 g d ts))
  → ∀ {n} (Γ : E.Context n) (ν : Environment n)
  → Valid Γ ν (A.raw-list g) → Valid Γ (λ i → read ν (tuple ts i)) (A.raw-list d)
typed-sub p = Model.interpret-proof model p
