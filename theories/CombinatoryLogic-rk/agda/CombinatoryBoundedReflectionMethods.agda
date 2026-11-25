{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedReflectionMethods where

-- Actual semantic closure of representation reflection and the final seven
-- formation methods. Every raw premise is consumed by a proved projection of
-- the same full243 derivation; target typing or source equality is not assumed.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import Cubical.Data.Unit using (tt)
open import FiniteSyntax using (fzero; fsuc)
import CombinatoryExpansionTyping as E
import CombinatoryRawExpansionData as Raw
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as L
import CombinatoryRawDelayedContexts as C
import CombinatoryRawDelayedExpansionSoundness as Sound
import CombinatoryBoundedContexts as B
import CombinatoryBoundedAlgebra as M
import CombinatoryBoundedClassifierEquality as Classifier
import CombinatoryBoundedCertificateInputs as Input
import CombinatoryBoundedIntrinsicSoundness as Old
import CombinatoryRawCertificateSoundness as RawSound
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryDelayedFormationRules as Formation
import ChurchRuleSemantics as Model
open import CombinatoryImageRules using (lookup)
open import CombinatoryBoundedDelayedSemantics

representation0 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas fzero)
representation0 σ ds ps = tt

representation1 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc fzero))
representation1 σ ds ps = tt

representation2 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc fzero)))
representation2 σ ds ps = tt

representation3 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc fzero))))
representation3 σ ds ps = tt

representation4 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc fzero)))))
representation4 σ ds ps = tt

representation5 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
representation5 σ ds ps = tt

representation6 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
representation6 σ ds ps = tt

representation7 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
representation7 σ ds ps = tt

representation8 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
representation8 σ ds ps = tt

representation9 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
representation9 σ ds ps = tt

representation10 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
representation10 σ ds ps = tt

representation11 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
representation11 σ ds ps = tt

representation12 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
representation12 σ ds ps = tt

representation13 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
representation13 σ ds ps = tt

representation14 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
representation14 σ ds ps = tt

representation15 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
representation15 σ ds ps = tt

representation16 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
representation16 σ ds ps = tt

representation17 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
representation17 σ ds ps = tt

representation18 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
representation18 σ ds ps = tt

representation19 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
representation19 σ ds ps = tt

representation20 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
representation20 σ ds ps = tt

representation21 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))
representation21 σ ds ps = tt

representation22 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))
representation22 σ ds ps = tt

representation23 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))
representation23 σ ds ps = tt

representation24 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))
representation24 σ ds ps = tt

representation25 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))
representation25 σ ds ps = tt

representation26 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))
representation26 σ ds ps = (ps fzero) , (ps (fsuc fzero)) , Input.equal (C.context (σ fzero)) (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (L.type (σ (fsuc (fsuc fzero)))) (L.type (σ (fsuc (fsuc (fsuc (fsuc fzero)))))) (Sound.type (ds (fsuc (fsuc fzero)))) (Sound.type (ds (fsuc (fsuc (fsuc fzero))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc fzero))))))

representation27 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))
representation27 σ ds ps = (ps fzero) , (ps (fsuc fzero)) , Input.equal (C.context (σ fzero)) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (L.term (σ (fsuc fzero))) (L.term (σ (fsuc (fsuc (fsuc (fsuc fzero)))))) (Sound.term (ds (fsuc (fsuc fzero)))) (Sound.term (ds (fsuc (fsuc (fsuc fzero))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc fzero))))))

representation28 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))
representation28 σ ds ps = (ps fzero) , (ps (fsuc fzero)) , λ Γ ν valid i → subst2 E.Equal (sym (cong (λ ts → Raw.read ν (L.at ts i)) (Sound.images (ds (fsuc (fsuc fzero)))))) (sym (cong (λ ts → Raw.read ν (L.at ts i)) (Sound.images (ds (fsuc (fsuc (fsuc fzero))))))) (Sound.images-equal (ds (fsuc (fsuc (fsuc (fsuc fzero))))) ν i)

representation29 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))
representation29 σ ds ps = Old.context (ds fzero)

representation30 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))
representation30 σ ds ps = B.context-equality (B.ContextEq.left (ps fzero) , snd (ps (fsuc fzero))) (B.ContextEq.right (ps fzero) , snd (ps (fsuc (fsuc fzero)))) (B.extend (B.ContextEq.declarations (ps fzero)) (Input.equal (C.context (σ fzero)) (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (L.type (σ (fsuc (fsuc (fsuc fzero))))) (L.type (σ (fsuc (fsuc (fsuc (fsuc fzero)))))) (Sound.type (ds (fsuc (fsuc (fsuc fzero))))) (Sound.type (ds (fsuc (fsuc (fsuc (fsuc fzero)))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))

representation31 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))
representation31 σ ds ps = B.context-refl {c = B.extend (C.old (σ fzero)) (Raw.number (σ (fsuc fzero))) (A.annotated (σ (fsuc (fsuc fzero))))} (Old.form (ds fzero))

representation32 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))
representation32 σ ds ps = B.context-sym (ps fzero)

representation33 : Model.ProofAction Semantic Formation.rules (lookup Representation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))
representation33 σ ds ps = B.context-trans (ps fzero) (ps (fsuc fzero))

formation0 : Model.ProofAction Semantic Formation.rules (lookup Formation.new-schemas fzero)
formation0 σ ds ps = (ps fzero) , snd (ps (fsuc fzero))

formation1 : Model.ProofAction Semantic Formation.rules (lookup Formation.new-schemas (fsuc fzero))
formation1 σ ds ps = (ps fzero) , Input.sorted (C.context (σ fzero)) (σ (fsuc (fsuc (fsuc fzero)))) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (σ (fsuc fzero)) (L.type (σ (fsuc (fsuc fzero)))) (C.entries (σ fzero) ∙ Sound.context (ds (fsuc fzero))) (Sound.type (ds (fsuc (fsuc fzero)))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc fzero)))))

formation2 : Model.ProofAction Semantic Formation.rules (lookup Formation.new-schemas (fsuc (fsuc fzero)))
formation2 σ ds ps = (ps fzero) , Input.typed (C.context (σ fzero)) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (L.term (σ (fsuc fzero))) (L.type (σ (fsuc (fsuc (fsuc fzero))))) (C.entries (σ fzero) ∙ Sound.context (ds (fsuc fzero))) (Sound.term (ds (fsuc (fsuc fzero)))) (Sound.type (ds (fsuc (fsuc (fsuc fzero))))) (Model.interpret RawSound.model (ds (fsuc (fsuc (fsuc (fsuc fzero))))))

formation3 : Model.ProofAction Semantic Formation.rules (lookup Formation.new-schemas (fsuc (fsuc (fsuc fzero))))
formation3 σ ds ps = (ps fzero) , (ps (fsuc fzero)) , Input.substitution (C.context (σ fzero)) (C.context (σ (fsuc fzero))) (σ (fsuc (fsuc (fsuc fzero)))) (σ (fsuc (fsuc (fsuc (fsuc fzero))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (L.images (σ (fsuc (fsuc fzero)))) (C.entries (σ fzero) ∙ Sound.context (ds (fsuc (fsuc fzero)))) (C.entries (σ (fsuc fzero)) ∙ Sound.context (ds (fsuc (fsuc (fsuc fzero))))) (Sound.images (ds (fsuc (fsuc (fsuc (fsuc fzero)))))) (ds (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))

formation4 : Model.ProofAction Semantic Formation.rules (lookup Formation.new-schemas (fsuc (fsuc (fsuc (fsuc fzero)))))
formation4 σ ds ps = fst (ps fzero)

formation5 : Model.ProofAction Semantic Formation.rules (lookup Formation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
formation5 σ ds ps = fst (fst (ps fzero)) , fst (fst (snd (ps fzero))) , Classifier.classifier-equal (C.context (σ fzero)) (L.term (σ (fsuc fzero))) (L.term (σ (fsuc (fsuc (fsuc (fsuc fzero)))))) (L.type (σ (fsuc (fsuc (fsuc fzero))))) (L.type (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fst (fst (fst (ps fzero)))) (snd (fst (ps fzero))) (snd (fst (snd (ps fzero)))) (snd (snd (ps fzero)))

formation6 : Model.ProofAction Semantic Formation.rules (lookup Formation.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
formation6 σ ds ps = B.context-refl {c = B.extend (C.old (σ fzero)) (Raw.number (σ (fsuc fzero))) (A.annotated (σ (fsuc (fsuc fzero))))} (ps fzero)

representation-methods : Model.ProofMethods Semantic Formation.rules Representation.new-schemas
representation-methods = representation0 , representation1 , representation2 , representation3 , representation4 , representation5 , representation6 , representation7 , representation8 , representation9 , representation10 , representation11 , representation12 , representation13 , representation14 , representation15 , representation16 , representation17 , representation18 , representation19 , representation20 , representation21 , representation22 , representation23 , representation24 , representation25 , representation26 , representation27 , representation28 , representation29 , representation30 , representation31 , representation32 , representation33 , tt

formation-methods : Model.ProofMethods Semantic Formation.rules Formation.new-schemas
formation-methods = formation0 , formation1 , formation2 , formation3 , formation4 , formation5 , formation6 , tt
