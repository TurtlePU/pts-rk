{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawDelayedExpansionSoundness where

-- Reverse expansion for arbitrary finite243 derivations, including malformed
-- intermediate fields. Finite identity/weakening lists are interpreted exactly;
-- no scope or typing premise is needed for these representation equations.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Unit using (Unit; tt)
import CombinatoryDataTree as D
import CombinatoryExpansionTyping as E
import CombinatoryExpansionRules as Expansion
import CombinatoryIntrinsicRules as Intrinsic
import CombinatoryIntrinsicEqualityRules as Equality
import CombinatoryDelayedPointRules as Points
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedLawRules as Laws
import CombinatoryDelayedFormationRules as Formation
import ChurchRuleSyntax as Rule
import ChurchRuleSemantics as Model
import CombinatoryRawCertificateSoundness as RawSound
import CombinatoryRawAnnotatedSoundness as AnnSound
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as Raw
open import CombinatoryRawExpansionData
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
pattern n40 = suc n39
pattern n41 = suc n40
pattern n42 = suc n41
pattern n43 = suc n42
pattern n44 = suc n43
pattern n45 = suc n44
pattern n46 = suc n45
pattern n47 = suc n46
pattern n48 = suc n47
pattern n49 = suc n48
pattern n50 = suc n49
pattern n51 = suc n50
pattern n52 = suc n51
pattern n53 = suc n52
pattern n54 = suc n53
pattern n55 = suc n54

meaning : Nat → D.Tree → Set
meaning n48 (f2 g d) = Raw.context g ≡ A.raw-list d
meaning n49 (f2 a t) = Raw.type a ≡ decode t
meaning n50 (f2 a t) = Raw.term a ≡ decode t
meaning n51 (f2 a ts) = Raw.images a ≡ A.raw-list ts
meaning n52 (f2 ts us) = Raw.map (rename suc) (A.raw-list ts) ≡ A.raw-list us
meaning n53 (f2 g ts) = Raw.identity (A.raw-list g) ≡ A.raw-list ts
meaning n54 (D.node ss (f2 ts us)) = Raw.map (replace (tuple ss)) (A.raw-list ts) ≡ A.raw-list us
meaning n55 (f2 ts us) = ∀ {n} (ν : Environment n) (i : Nat) → E.Equal (read ν (Raw.at (A.raw-list ts) i)) (read ν (Raw.at (A.raw-list us) i))
meaning _ _ = Unit
Semantic : D.Tree → Set
Semantic D.leaf = Unit
Semantic (D.node tag fields) = meaning (number tag) fields

replacement : (s : A.Terms) (ts : D.Tree) (t u : Term)
  → s ≡ A.raw-list ts → t ≡ u
  → replace (Raw.at s) t ≡ replace (tuple ts) u
replacement ss ts t u p q = cong₂ (λ vs v → replace (Raw.at vs) v) p q
  ∙ cong (λ f → replace f u) (funExt (Raw.raw-at ts))

mapping : (ss ts : A.Terms) (us vs : D.Tree)
  → ss ≡ A.raw-list us → ts ≡ A.raw-list vs
  → Raw.map (replace (Raw.at ss)) ts ≡ Raw.map (replace (tuple us)) (A.raw-list vs)
mapping ss ts us vs p q = cong₂ (λ xs ys → Raw.map (replace (Raw.at xs)) ys) p q
  ∙ cong (λ f → Raw.map (replace f) (A.raw-list vs)) (funExt (Raw.raw-at us))

method0 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas fzero)
method0 σ ds ps = AnnSound.context (ds fzero)

method1 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc fzero))
method1 σ ds ps = cong₂ A.cons (ps (fsuc fzero)) (ps fzero)

method2 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc fzero)))
method2 σ ds ps = AnnSound.expanded (ds fzero)

method3 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc fzero))))
method3 σ ds ps = refl

method4 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc fzero)))))
method4 σ ds ps = cong₂ product (ps fzero) (ps (fsuc fzero))

method5 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
method5 σ ds ps = (ps fzero)

method6 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
method6 σ ds ps = replacement (Raw.images (σ (fsuc (fsuc fzero)))) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (Raw.type (σ (fsuc fzero))) (decode (σ (fsuc (fsuc (fsuc fzero))))) (ps (fsuc fzero)) (ps fzero) ∙ Model.interpret RawSound.model (ds (fsuc (fsuc fzero)))

method7 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
method7 σ ds ps = AnnSound.expanded (ds fzero)

method8 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
method8 σ ds ps = refl

method9 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
method9 σ ds ps = refl

method10 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
method10 σ ds ps = cong₂ application (ps fzero) (ps (fsuc fzero))

method11 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
method11 σ ds ps = replacement (Raw.images (σ (fsuc (fsuc fzero)))) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (Raw.term (σ (fsuc fzero))) (decode (σ (fsuc (fsuc (fsuc fzero))))) (ps (fsuc fzero)) (ps fzero) ∙ Model.interpret RawSound.model (ds (fsuc (fsuc fzero)))

method12 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
method12 σ ds ps = AnnSound.images (ds fzero)

method13 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
method13 σ ds ps = refl

method14 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
method14 σ ds ps = cong Raw.identity (ps fzero) ∙ (ps (fsuc fzero))

method15 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
method15 σ ds ps = cong (Raw.map (rename suc)) (cong Raw.identity (ps fzero) ∙ (ps (fsuc fzero))) ∙ (ps (fsuc (fsuc fzero)))

method16 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
method16 σ ds ps = cong₂ A.cons (ps (fsuc fzero)) (ps fzero)

method17 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
method17 σ ds ps = mapping (Raw.images (σ (fsuc fzero))) (Raw.images (σ (fsuc (fsuc fzero)))) (σ (fsuc (fsuc (fsuc fzero)))) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (ps fzero) (ps (fsuc fzero)) ∙ (ps (fsuc (fsuc fzero)))

method18 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
method18 σ ds ps = refl

method19 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
method19 σ ds ps = cong₂ A.cons (Model.interpret RawSound.model (ds fzero)) (ps (fsuc fzero))

method20 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
method20 σ ds ps = refl

method21 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))
method21 σ ds ps = cong (A.cons (free zero)) (cong (Raw.map (rename suc)) (ps fzero) ∙ (ps (fsuc fzero)))

method22 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))
method22 σ ds ps = refl

method23 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))
method23 σ ds ps = cong₂ A.cons (Model.interpret RawSound.model (ds fzero)) (ps (fsuc fzero))

method24 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))
method24 σ ds ps = λ ν i → E.reflexivity

method25 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))
method25 σ ds ps = λ ν → λ { zero → Model.interpret RawSound.model (ds fzero) ν ; (suc i) → (ps (fsuc fzero)) ν i }

method26 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))
method26 σ ds ps = tt

method27 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))
method27 σ ds ps = tt

method28 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))
method28 σ ds ps = tt

method29 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))
method29 σ ds ps = tt

method30 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))
method30 σ ds ps = tt

method31 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))
method31 σ ds ps = tt

method32 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))
method32 σ ds ps = tt

method33 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))
method33 σ ds ps = tt

points-methods : Model.ProofMethods Semantic Formation.rules Points.schemas
points-methods = (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , (λ σ ds ps → tt) , tt

representation-new : Model.ProofMethods Semantic Formation.rules Representation.new-schemas
representation-new = method0 , method1 , method2 , method3 , method4 , method5 , method6 , method7 , method8 , method9 , method10 , method11 , method12 , method13 , method14 , method15 , method16 , method17 , method18 , method19 , method20 , method21 , method22 , method23 , method24 , method25 , method26 , method27 , method28 , method29 , method30 , method31 , method32 , method33 , tt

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

context : ∀ {g d} → Rule.Derivation Formation.rules (D.tag 48 (D.field2 g d)) → Raw.context g ≡ A.raw-list d
context p = Model.interpret-proof model p
type : ∀ {a t} → Rule.Derivation Formation.rules (D.tag 49 (D.field2 a t)) → Raw.type a ≡ decode t
type p = Model.interpret-proof model p
term : ∀ {a t} → Rule.Derivation Formation.rules (D.tag 50 (D.field2 a t)) → Raw.term a ≡ decode t
term p = Model.interpret-proof model p
images : ∀ {a ts} → Rule.Derivation Formation.rules (D.tag 51 (D.field2 a ts)) → Raw.images a ≡ A.raw-list ts
images p = Model.interpret-proof model p
images-equal : ∀ {ts us} → Rule.Derivation Formation.rules (D.tag 55 (D.field2 ts us))
  → ∀ {n} (ν : Environment n) (i : Nat) → E.Equal (read ν (Raw.at (A.raw-list ts) i)) (read ν (Raw.at (A.raw-list us) i))
images-equal p = Model.interpret-proof model p
