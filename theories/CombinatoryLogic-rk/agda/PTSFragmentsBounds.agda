{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsBounds where

-- The grade controls internal syntax fields, not merely the outer type rank.
-- All four annotation children, rank/universe literals, context declarations
-- and substitution images are covered by these actual carrier projections.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans)
open import NativeRanks using (max-left; max-right)
open import PTSFragments
import PTSNormal as P
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedSubstitutions as S
import CombinatoryNormalContextData as D
import CombinatoryAnnotatedCode as A
import CatalogueStages as Stage
import CombinatoryCodeLevels as Levels
import CombinatoryFullMeasure as Full
import CumulativeRestriction as R
import PTSFragmentMeasure as M
import FragmentCodeBounds as B
private module Code = A.Syntax A.CatalogueAtom
private variable g n m r : Nat

scope : (Γ : Con g) → P.length (readCon Γ) ≤ g
scope Γ = ≤-trans (B.telescope-scope (G.Con.telescope (snd (readCon Γ)))) (R.bound Γ)

type-rank : {Γ : Con g} (T : Ty Γ r) → r ≤ g
type-rank T = ≤-trans (max-left _ _) (R.bound T)
type-payload : {Γ : Con g} (T : Ty Γ r) → B.measure (G.Ty.code (R.value T)) ≤ g
type-payload T = ≤-trans (max-right _ _) (R.bound T)
type-nodes : {Γ : Con g} (T : Ty Γ r) → Full.size (G.Ty.code (R.value T)) ≤ g
type-nodes {Γ = Γ} T = ≤-trans (B.size-bounded _) (type-payload {Γ = Γ} T)
type-levels : {Γ : Con g} (T : Ty Γ r) → Levels.Levels g (G.Ty.code (R.value T))
type-levels {Γ = Γ} T = Levels.levels-monotone (G.Ty.code (R.value T))
  (type-payload {Γ = Γ} T) (B.levels-bounded (G.Ty.code (R.value T)))

term-payload : {Γ : Con g} {T : Ty Γ r} (t : TmAt Γ T)
  → B.measure (G.Tm.code (R.value t)) ≤ g
term-payload = R.bound
term-nodes : {Γ : Con g} {T : Ty Γ r} (t : TmAt Γ T)
  → Full.size (G.Tm.code (R.value t)) ≤ g
term-nodes t = ≤-trans (B.size-bounded _) (R.bound t)
term-levels : {Γ : Con g} {T : Ty Γ r} (t : TmAt Γ T)
  → Levels.Levels g (G.Tm.code (R.value t))
term-levels t = Levels.levels-monotone (G.Tm.code (R.value t))
  (R.bound t) (B.levels-bounded (G.Tm.code (R.value t)))

value-payload : {Γ : Con g} (t : Tm Γ)
  → B.measure (G.Tm.code (G.Value.term (R.value t))) ≤ g
value-payload t = ≤-trans (max-right _ _) (R.bound t)
value-levels : {Γ : Con g} (t : Tm Γ)
  → Levels.Levels g (G.Tm.code (G.Value.term (R.value t)))
value-levels {Γ = Γ} t = Levels.levels-monotone (G.Tm.code (G.Value.term (R.value t)))
  (value-payload {Γ = Γ} t) (B.levels-bounded (G.Tm.code (G.Value.term (R.value t))))

declaration-rank : (Γ : Con g) (i : Fin (P.length (readCon Γ)))
  → fst (D.declarations (G.Con.telescope (snd (readCon Γ))) i) ≤ g
declaration-rank Γ i = ≤-trans
  (fst (B.environment-fields (G.Con.telescope (snd (readCon Γ))) i)) (R.bound Γ)
declaration-nodes : (Γ : Con g) (i : Fin (P.length (readCon Γ)))
  → Full.size (snd (D.declarations (G.Con.telescope (snd (readCon Γ))) i)) ≤ g
declaration-nodes Γ i = ≤-trans
  (snd (snd (B.environment-fields (G.Con.telescope (snd (readCon Γ))) i))) (R.bound Γ)
declaration-levels : (Γ : Con g) (i : Fin (P.length (readCon Γ)))
  → Levels.Levels g (snd (D.declarations (G.Con.telescope (snd (readCon Γ))) i))
declaration-levels Γ i = Levels.levels-monotone
  (snd (D.declarations (G.Con.telescope (snd (readCon Γ))) i)) (R.bound Γ)
  (fst (snd (B.environment-fields (G.Con.telescope (snd (readCon Γ))) i)))

images-member : (σ : Fin m → Code.Code n) (i : Fin m) → B.measure (σ i) ≤ M.images σ
images-member {m = zero} σ ()
images-member {m = suc m} σ i = Stage.fin-cases
  (λ i → B.measure (σ i) ≤ M.images σ) i (max-left _ _)
  (λ j → ≤-trans (images-member (λ k → σ (fsuc k)) j) (max-right _ _))

image-payload : {Γ Δ : Con g} (σ : Sub Γ Δ) (i : Fin (P.length (readCon Δ)))
  → B.measure (S.Sub.images (R.value σ) i) ≤ g
image-payload σ i = ≤-trans (images-member (S.Sub.images (R.value σ)) i) (R.bound σ)
image-nodes : {Γ Δ : Con g} (σ : Sub Γ Δ) (i : Fin (P.length (readCon Δ)))
  → Full.size (S.Sub.images (R.value σ) i) ≤ g
image-nodes {Γ = Γ} {Δ = Δ} σ i = ≤-trans (B.size-bounded _)
  (image-payload {Γ = Γ} {Δ = Δ} σ i)
image-levels : {Γ Δ : Con g} (σ : Sub Γ Δ) (i : Fin (P.length (readCon Δ)))
  → Levels.Levels g (S.Sub.images (R.value σ) i)
image-levels {Γ = Γ} {Δ = Δ} σ i = Levels.levels-monotone (S.Sub.images (R.value σ) i)
  (image-payload {Γ = Γ} {Δ = Δ} σ i) (B.levels-bounded (S.Sub.images (R.value σ) i))
