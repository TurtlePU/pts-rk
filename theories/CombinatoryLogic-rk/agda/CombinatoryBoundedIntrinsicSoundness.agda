{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedIntrinsicSoundness where

-- Semantic formation for the original intrinsic prefix inside ANY full243
-- derivation. Unlike expansion alone, these judgments retain every declared
-- rank, both substitution contexts, and actual independent typing evidence.
open import PTSPrelude
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import FiniteSyntax using (fzero; fsuc)
import CombinatoryDataTree as D
import CombinatoryRawAnnotatedData as A
import CombinatoryRawAnnotatedSoundness as Ann
import CombinatoryRawDelayedContexts as Contexts
import CombinatoryBoundedContexts as B
import CombinatoryBoundedAlgebra as M
import CombinatoryExpansionTyping as E
open import Cubical.Foundations.Prelude using (subst2)
import CombinatoryBoundedCertificateInputs as Input
import CombinatoryRawCertificateSoundness as RawSound
import ChurchRuleSyntax as Rule
import ChurchRuleSemantics as Model
import CombinatoryExpansionRules as Expansion
import CombinatoryIntrinsicRules as Intrinsic
import CombinatoryIntrinsicEqualityRules as Equality
import CombinatoryDelayedPointRules as Points
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedLawRules as Laws
import CombinatoryDelayedFormationRules as Formation
open import CombinatoryRawExpansionData
open import CombinatoryRawHeadData using (f3; f4)
import CombinatoryRawDelayedData as Lists
open import CombinatoryImageRules using (lookup)
open import CombinatoryRawExpansionSemantics using (n25)
pattern n26 = suc n25
pattern n27 = suc n26
pattern n28 = suc n27
pattern n29 = suc n28
pattern n30 = suc n29
pattern n31 = suc n30
pattern n32 = suc n31
pattern n33 = suc n32
pattern n34 = suc n33
pattern n35 = suc n34
pattern n36 = suc n35
pattern n37 = suc n36
pattern n38 = suc n37
pattern n39 = suc n38

Form : B.Context → Nat → Term → Set
Form c r A = B.Good c × B.Sorted c r A
Has : B.Context → Term → Nat → Term → Set
Has c t r A = Form c r A × B.Typed c t A
Sub : B.Context → B.Context → A.Terms → Set
Sub c d σ = B.Good c × B.Good d × B.Sub c d (Lists.at σ)

meaning : Nat → D.Tree → Set
meaning n30 (f1 g) = B.Good (Contexts.old g)
meaning n31 (f3 g r a) = Form (Contexts.old g) (number r) (A.annotated a)
meaning n32 (f4 g t r a) = Has (Contexts.old g) (A.annotated t) (number r) (A.annotated a)
meaning n34 (f3 g d ss) = Sub (Contexts.old g) (Contexts.old d) (A.images ss)
meaning n35 (f2 ss ts) = ∀ {n} (ν : Environment n) (i : Nat) → E.Equal (read ν (Lists.at (A.images ss) i)) (read ν (Lists.at (A.images ts) i))
meaning n36 (f2 g d) = B.ContextEq (Contexts.old g) (Contexts.old d)
meaning n37 (f3 g (f2 a t) (f2 b u)) = M.TypeEq (Contexts.old g) (number a) (A.annotated t) (number b) (A.annotated u)
meaning n38 (f3 g (f3 t a T) (f3 u b U)) = M.TermEq (Contexts.old g) (A.annotated t) (number a) (A.annotated T) (A.annotated u) (number b) (A.annotated U)
meaning n39 (f4 g d ss ts) = M.SubEq (Contexts.old g) (Contexts.old d) (A.images ss) (A.images ts)
meaning _ _ = Unit
Semantic : D.Tree → Set
Semantic D.leaf = Unit
Semantic (D.node h fs) = meaning (number h) fs

method0 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas fzero)
method0 σ ds ps = tt

method1 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc fzero))
method1 σ ds ps = tt

method2 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc fzero)))
method2 σ ds ps = tt

method3 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc fzero))))
method3 σ ds ps = tt

method4 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc fzero)))))
method4 σ ds ps = tt

method5 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
method5 σ ds ps = tt

method6 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
method6 σ ds ps = tt

method7 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
method7 σ ds ps = tt

method8 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
method8 σ ds ps = tt

method9 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
method9 σ ds ps = tt

method10 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
method10 σ ds ps = tt

method11 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
method11 σ ds ps = tt

method12 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
method12 σ ds ps = tt

method13 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
method13 σ ds ps = (ps fzero) , Input.sorted (Contexts.old (σ fzero)) (σ (fsuc (fsuc (fsuc fzero)))) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (σ (fsuc fzero)) (A.annotated (σ (fsuc (fsuc fzero)))) (Contexts.entries-old (σ fzero) ∙ Ann.context (ds (fsuc fzero))) (Ann.expanded (ds (fsuc (fsuc (fsuc fzero))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc fzero))))))

method14 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
method14 σ ds ps = (ps fzero) , Input.sorted (Contexts.old (σ fzero)) (σ (fsuc (fsuc (fsuc fzero)))) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (σ (fsuc fzero)) (A.annotated (σ (fsuc (fsuc fzero)))) (Contexts.entries-old (σ fzero) ∙ Ann.context (ds (fsuc fzero))) (Ann.expanded (ds (fsuc (fsuc (fsuc fzero))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc fzero))))))

method15 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
method15 σ ds ps = (ps fzero) , Input.typed (Contexts.old (σ fzero)) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (A.annotated (σ (fsuc fzero))) (A.annotated (σ (fsuc (fsuc (fsuc fzero))))) (Contexts.entries-old (σ fzero) ∙ Ann.context (ds (fsuc fzero))) (Ann.expanded (ds (fsuc (fsuc (fsuc fzero))))) (Ann.expanded (ds (fsuc (fsuc (fsuc (fsuc fzero)))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))

method16 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
method16 σ ds ps = tt

method17 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
method17 σ ds ps = tt

method18 : Model.ProofAction Semantic Formation.rules (lookup Intrinsic.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
method18 σ ds ps = (ps fzero) , (ps (fsuc fzero)) , Input.substitution (Contexts.old (σ fzero)) (Contexts.old (σ (fsuc fzero))) (σ (fsuc (fsuc (fsuc fzero)))) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (A.images (σ (fsuc (fsuc fzero)))) (Contexts.entries-old (σ fzero) ∙ Ann.context (ds (fsuc (fsuc fzero)))) (Contexts.entries-old (σ (fsuc fzero)) ∙ Ann.context (ds (fsuc (fsuc (fsuc fzero))))) (Ann.images (ds (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (ds (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))

equality0 : Model.ProofAction Semantic Formation.rules (lookup Equality.new-schemas fzero)
equality0 σ ds ps = λ ν i → E.reflexivity

equality1 : Model.ProofAction Semantic Formation.rules (lookup Equality.new-schemas (fsuc fzero))
equality1 σ ds ps = λ ν → λ { zero → subst2 E.Equal (sym (cong (read ν) (Ann.expanded (ds fzero)))) (sym (cong (read ν) (Ann.expanded (ds (fsuc fzero))))) (Model.interpret RawSound.model (ds (fsuc (fsuc fzero))) ν) ; (suc i) → (ps (fsuc (fsuc (fsuc fzero)))) ν i }

equality2 : Model.ProofAction Semantic Formation.rules (lookup Equality.new-schemas (fsuc (fsuc fzero)))
equality2 σ ds ps = B.context-equality tt tt B.empty

equality3 : Model.ProofAction Semantic Formation.rules (lookup Equality.new-schemas (fsuc (fsuc (fsuc fzero))))
equality3 σ ds ps = B.context-equality (B.ContextEq.left (ps fzero) , snd (ps (fsuc fzero))) (B.ContextEq.right (ps fzero) , snd (ps (fsuc (fsuc fzero)))) (B.extend (B.ContextEq.declarations (ps fzero)) (Input.equal (Contexts.old (σ fzero)) (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (A.annotated (σ (fsuc (fsuc (fsuc fzero))))) (A.annotated (σ (fsuc (fsuc (fsuc (fsuc fzero)))))) (Ann.expanded (ds (fsuc (fsuc (fsuc fzero))))) (Ann.expanded (ds (fsuc (fsuc (fsuc (fsuc fzero)))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))

equality4 : Model.ProofAction Semantic Formation.rules (lookup Equality.new-schemas (fsuc (fsuc (fsuc (fsuc fzero)))))
equality4 σ ds ps = (ps fzero) , (ps (fsuc fzero)) , Input.equal (Contexts.old (σ fzero)) (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (A.annotated (σ (fsuc (fsuc fzero)))) (A.annotated (σ (fsuc (fsuc (fsuc (fsuc fzero)))))) (Ann.expanded (ds (fsuc (fsuc fzero)))) (Ann.expanded (ds (fsuc (fsuc (fsuc fzero))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc fzero))))))

equality5 : Model.ProofAction Semantic Formation.rules (lookup Equality.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
equality5 σ ds ps = (ps fzero) , (ps (fsuc fzero)) , Input.equal (Contexts.old (σ fzero)) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (A.annotated (σ (fsuc fzero))) (A.annotated (σ (fsuc (fsuc (fsuc (fsuc fzero)))))) (Ann.expanded (ds (fsuc (fsuc fzero)))) (Ann.expanded (ds (fsuc (fsuc (fsuc fzero))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc fzero))))))

equality6 : Model.ProofAction Semantic Formation.rules (lookup Equality.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
equality6 σ ds ps = (ps fzero) , (ps (fsuc fzero)) , λ Γ ν valid i → (ps (fsuc (fsuc fzero))) ν i

expansion-methods : Model.ProofMethods Semantic Formation.rules Expansion.schemas
expansion-methods = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

intrinsic-new : Model.ProofMethods Semantic Formation.rules Intrinsic.new-schemas
intrinsic-new = method0 , method1 , method2 , method3 , method4 , method5 , method6 , method7 , method8 , method9 , method10 , method11 , method12 , method13 , method14 , method15 , method16 , method17 , method18 , tt

intrinsic-methods : Model.ProofMethods Semantic Formation.rules Intrinsic.schemas
intrinsic-methods = Model.append-proof {P = Semantic} {rules = Formation.rules} {rs = Expansion.schemas} {ss = Intrinsic.new-schemas} expansion-methods intrinsic-new

equality-new : Model.ProofMethods Semantic Formation.rules Equality.new-schemas
equality-new = equality0 , equality1 , equality2 , equality3 , equality4 , equality5 , equality6 , tt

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

good : ∀ {g} → Rule.Derivation Formation.rules (D.tag 30 (D.field1 g)) → B.Good (Contexts.old g)
good p = Model.interpret-proof model p
form : ∀ {g r a} → Rule.Derivation Formation.rules (D.tag 31 (D.field3 g r a))
  → Form (Contexts.old g) (number r) (A.annotated a)
form p = Model.interpret-proof model p
has : ∀ {g t r a} → Rule.Derivation Formation.rules (D.tag 32 (D.field4 g t r a))
  → Has (Contexts.old g) (A.annotated t) (number r) (A.annotated a)
has p = Model.interpret-proof model p
sub : ∀ {g d ss} → Rule.Derivation Formation.rules (D.tag 34 (D.field3 g d ss))
  → Sub (Contexts.old g) (Contexts.old d) (A.images ss)
sub p = Model.interpret-proof model p
context : ∀ {g d} → Rule.Derivation Formation.rules (D.tag 36 (D.field2 g d)) → B.ContextEq (Contexts.old g) (Contexts.old d)
context p = Model.interpret-proof model p
type-equality : ∀ {g a t b u} → Rule.Derivation Formation.rules (D.tag 37 (D.field3 g (D.field2 a t) (D.field2 b u)))
  → M.TypeEq (Contexts.old g) (number a) (A.annotated t) (number b) (A.annotated u)
type-equality p = Model.interpret-proof model p
term-equality : ∀ {g t a T u b U} → Rule.Derivation Formation.rules (D.tag 38 (D.field3 g (D.field3 t a T) (D.field3 u b U)))
  → M.TermEq (Contexts.old g) (A.annotated t) (number a) (A.annotated T) (A.annotated u) (number b) (A.annotated U)
term-equality p = Model.interpret-proof model p
sub-equality : ∀ {g d ss ts} → Rule.Derivation Formation.rules (D.tag 39 (D.field4 g d ss ts))
  → M.SubEq (Contexts.old g) (Contexts.old d) (A.images ss) (A.images ts)
sub-equality p = Model.interpret-proof model p
