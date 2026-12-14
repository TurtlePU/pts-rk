{-# OPTIONS --cubical --safe --guardedness #-}
module CheckedSubstitutionExamples where

open import PTSPrelude
open import FiniteSyntax using (fzero)
import CombinatoryCheckedSubstitutions as Sub
open import CombinatoryCheckedNormal
import CombinatoryCheckedOperations as M
import CombinatoryCheckedComprehension as S
import CombinatoryCheckedReindexing as R
import CombinatoryCheckedComposition as C

private
  Γ = M.empty
  A : Ty Γ zero
  A = M.universe Γ zero
  Δ = M.extension Γ A
  B : Ty Δ zero
  B = M.weaken-type Γ A A
  x : Tm A
  x = M.as-term Γ (M.universe Γ 3)
  σ = S.pair A (S.identity Γ) x

whole-variable-refl : R.reindex-term σ (M.newest Γ A) ≡ x
whole-variable-refl = refl

whole-reindexed-type-refl : R.reindex-type σ B ≡ A
whole-reindexed-type-refl = refl

whole-composed-substitution-refl : C.compose (S.identity Δ) σ ≡ σ
whole-composed-substitution-refl = refl

right-composition-component-refl : Sub.Sub.images (C.compose σ (S.identity Γ)) fzero ≡ Tm.code x
right-composition-component-refl = refl

private
  F = M.product Γ A B
  Θ = M.extension Γ F
  D = M.weaken-type Γ F A
  E = M.weaken-type Θ D D
  ident : Tm F
  ident = M.function Γ A {B} (M.newest Γ A)
  applied : Tm (M.instantiate Θ D E (M.weaken-term Γ F x))
  applied = M.application Θ D E (M.newest Γ F) (M.weaken-term Γ F x)
  replace-function = S.pair F (S.identity Γ) ident

created-beta-redex-refl : R.reindex-term replace-function applied ≡ x
created-beta-redex-refl = refl
