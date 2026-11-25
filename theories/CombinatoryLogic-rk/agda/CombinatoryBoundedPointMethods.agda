{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedPointMethods where

-- All22 delayed point methods for the actual bounded semantic family.
-- This file proves rule closure, not yet the whole243 induction.
open import PTSPrelude
open import Cubical.Data.Unit using (tt)
open import FiniteSyntax using (fzero; fsuc)
import CombinatoryDataTree as D
import CombinatoryRawExpansionData as Raw
import CombinatoryRawDelayedData as L
import CombinatoryRawDelayedContexts as C
import CombinatoryBoundedContexts as B
import CombinatoryBoundedAlgebra as M
import CombinatoryBoundedIntrinsicSoundness as Old
import CombinatoryRawCertificateSoundness as RawSound
import CombinatoryDelayedPointRules as Points
import CombinatoryDelayedFormationRules as Formation
import ChurchRuleSemantics as Model
open import CombinatoryImageRules using (lookup)
open import CombinatoryBoundedDelayedSemantics

method0 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas fzero)
method0 σ ds ps = Old.good (ds fzero)

method1 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc fzero))
method1 σ ds ps = (ps fzero) , snd (ps (fsuc fzero))

method2 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc fzero)))
method2 σ ds ps = Old.form (ds fzero)

method3 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc fzero))))
method3 σ ds ps = Old.has (ds fzero)

method4 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc fzero)))))
method4 σ ds ps = Old.sub (ds fzero)

method5 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
method5 σ ds ps = M.universe (C.context (σ fzero)) (ps fzero) (Raw.number (σ (fsuc fzero)))

method6 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
method6 σ ds ps = subst (λ r → M.Form (C.context (σ fzero)) r (Raw.product (L.type (σ (fsuc (fsuc (fsuc fzero))))) (L.type (σ (fsuc (fsuc (fsuc (fsuc fzero)))))))) (Model.interpret RawSound.model (ds (fsuc (fsuc fzero)))) (M.product {c = (C.context (σ fzero))} {a = (Raw.number (σ (fsuc fzero)))} {b = (Raw.number (σ (fsuc (fsuc fzero))))} {A = (L.type (σ (fsuc (fsuc (fsuc fzero)))))} {C = (L.type (σ (fsuc (fsuc (fsuc (fsuc fzero))))))} (ps fzero) (ps (fsuc fzero)))

method7 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
method7 σ ds ps = M.decode {c = (C.context (σ fzero))} {r = (Raw.number (σ (fsuc fzero)))} {t = (L.term (σ (fsuc (fsuc fzero))))} (ps fzero)

method8 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
method8 σ ds ps = M.type-action {c = (C.context (σ fzero))} {d = (C.context (σ (fsuc fzero)))} {r = (Raw.number (σ (fsuc (fsuc fzero))))} {A = (L.type (σ (fsuc (fsuc (fsuc fzero)))))} {σ = (L.images (σ (fsuc (fsuc (fsuc (fsuc fzero))))))} (ps fzero) (ps (fsuc fzero))

method9 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
method9 σ ds ps = M.term-universe (C.context (σ fzero)) (ps fzero) (Raw.number (σ (fsuc fzero)))

method10 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
method10 σ ds ps = subst (λ ss → M.Has (B.extend (C.context (σ fzero)) (Raw.number (σ (fsuc fzero))) (L.type (σ (fsuc (fsuc fzero))))) (Raw.free zero) (Raw.number (σ (fsuc fzero))) (Raw.replace (L.at ss) (L.type (σ (fsuc (fsuc fzero)))))) (sym (weakening-path (σ fzero))) (M.newest {c = (C.context (σ fzero))} {r = (Raw.number (σ (fsuc fzero)))} {A = (L.type (σ (fsuc (fsuc fzero))))} (ps fzero))

method11 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
method11 σ ds ps = subst (λ ss → M.Has (C.context (σ fzero)) (Raw.application (L.term (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (L.term (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (Raw.number (σ (fsuc (fsuc fzero)))) (Raw.replace (L.at ss) (L.type (σ (fsuc (fsuc (fsuc (fsuc fzero)))))))) (sym (singleton-path (σ fzero) (L.term (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (M.application {c = (C.context (σ fzero))} {a = (Raw.number (σ (fsuc fzero)))} {b = (Raw.number (σ (fsuc (fsuc fzero))))} {A = (L.type (σ (fsuc (fsuc (fsuc fzero)))))} {C = (L.type (σ (fsuc (fsuc (fsuc (fsuc fzero))))))} {f = (L.term (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))} {x = (L.term (σ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))} (ps fzero) (ps (fsuc fzero)) (subst (λ r → M.Has (C.context (σ fzero)) (L.term (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) r (Raw.product (L.type (σ (fsuc (fsuc (fsuc fzero))))) (L.type (σ (fsuc (fsuc (fsuc (fsuc fzero)))))))) (sym (Model.interpret RawSound.model (ds (fsuc (fsuc fzero))))) (ps (fsuc (fsuc (fsuc fzero))))) (ps (fsuc (fsuc (fsuc (fsuc fzero))))))

method12 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
method12 σ ds ps = M.term-action {c = (C.context (σ fzero))} {d = (C.context (σ (fsuc fzero)))} {r = (Raw.number (σ (fsuc (fsuc (fsuc fzero)))))} {t = (L.term (σ (fsuc (fsuc fzero))))} {A = (L.type (σ (fsuc (fsuc (fsuc (fsuc fzero))))))} {σ = (L.images (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))} (ps fzero) (ps (fsuc fzero))

method13 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
method13 σ ds ps = M.empty (C.context (σ fzero)) (ps fzero)

method14 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
method14 σ ds ps = subst (M.Sub (C.context (σ fzero)) (C.context (σ fzero))) (sym (identity-path (σ fzero))) (M.identity (C.context (σ fzero)) (ps fzero))

method15 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
method15 σ ds ps = subst (M.Sub (B.extend (C.context (σ fzero)) (Raw.number (σ (fsuc fzero))) (L.type (σ (fsuc (fsuc fzero))))) (C.context (σ fzero))) (sym (weakening-path (σ fzero))) (M.weakening {c = (C.context (σ fzero))} {r = (Raw.number (σ (fsuc fzero)))} {A = (L.type (σ (fsuc (fsuc fzero))))} (ps fzero))

method16 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
method16 σ ds ps = M.pair {c = (C.context (σ fzero))} {d = (C.context (σ (fsuc fzero)))} {r = (Raw.number (σ (fsuc (fsuc fzero))))} {A = (L.type (σ (fsuc (fsuc (fsuc fzero)))))} {σ = (L.images (σ (fsuc (fsuc (fsuc (fsuc fzero))))))} {t = (L.term (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))} (ps fzero) (ps (fsuc fzero)) (ps (fsuc (fsuc fzero)))

method17 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
method17 σ ds ps = M.composition {c = (C.context (σ fzero))} {d = (C.context (σ (fsuc fzero)))} {e = (C.context (σ (fsuc (fsuc fzero))))} {σ = (L.images (σ (fsuc (fsuc (fsuc fzero)))))} {τ = (L.images (σ (fsuc (fsuc (fsuc (fsuc fzero))))))} (ps fzero) (ps (fsuc fzero))

method18 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
method18 σ ds ps = M.convert {c = (C.context (σ fzero))} {t = (L.term (σ (fsuc fzero)))} {a = (Raw.number (σ (fsuc (fsuc fzero))))} {A = (L.type (σ (fsuc (fsuc (fsuc fzero)))))} {b = (Raw.number (σ (fsuc (fsuc (fsuc (fsuc fzero))))))} {C = (L.type (σ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))} (ps fzero) (ps (fsuc fzero))

method19 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
method19 σ ds ps = M.form-context {c = (C.context (σ fzero))} {d = (C.context (σ (fsuc fzero)))} {r = (Raw.number (σ (fsuc (fsuc fzero))))} {A = (L.type (σ (fsuc (fsuc (fsuc fzero)))))} (ps fzero) (ps (fsuc fzero))

method20 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
method20 σ ds ps = M.term-context {c = (C.context (σ fzero))} {d = (C.context (σ (fsuc fzero)))} {t = (L.term (σ (fsuc (fsuc fzero))))} {r = (Raw.number (σ (fsuc (fsuc (fsuc fzero)))))} {A = (L.type (σ (fsuc (fsuc (fsuc (fsuc fzero))))))} (ps fzero) (ps (fsuc fzero))

method21 : Model.ProofAction Semantic Formation.rules (lookup Points.new-schemas (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))
method21 σ ds ps = M.sub-context {c = (C.context (σ fzero))} {c′ = (C.context (σ (fsuc fzero)))} {d = (C.context (σ (fsuc (fsuc fzero))))} {d′ = (C.context (σ (fsuc (fsuc (fsuc fzero)))))} {σ = (L.images (σ (fsuc (fsuc (fsuc (fsuc fzero))))))} (ps fzero) (ps (fsuc fzero)) (ps (fsuc (fsuc fzero)))

methods : Model.ProofMethods Semantic Formation.rules Points.new-schemas
methods = method0 , method1 , method2 , method3 , method4 , method5 , method6 , method7 , method8 , method9 , method10 , method11 , method12 , method13 , method14 , method15 , method16 , method17 , method18 , method19 , method20 , method21 , tt
