{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelAtomTypes where

-- Classifier agreement for the literal K/P type expressions in the common
-- normal model. This does not assume or define a source-QIIRT interpreter.
open import PTSPrelude
open import BoundedReduction hiding (app)
open import NativeTyping using (beta-sym; beta-trans)
open import NativeAlgebra using (replace-renaming)
open import NativeInversion using (beta-path)
open import NormalizedFamilies
import NormalizedComprehension as N
import NormalizedNaturalModel as M
import NormalizedModelComprehension as C
import NormalizedModelLogical as L
import NormalizedModelAtoms as Atoms
import NativeCombinators as Native
import Cubical.HITs.PropositionalTruncation as PT

wk : {Γ : M.Con} {r : Nat} (A : M.Ty Γ r) → M.Sub (M.ext Γ A) Γ
wk {Γ} A = C.fstS {M.ext Γ A} {Γ} {A = A} (M.id {Γ = M.ext Γ A})

weaken-code : {Γ : M.Con} {a b : Nat} (A : M.Ty Γ a) (B : M.Ty Γ b)
  → term (M.subTy {M.ext Γ B} {Γ} A (wk {Γ} B)) ≡ shift (term A)
weaken-code {Γ} A B = normal-equal
  {t = term (M.subTy {M.ext Γ B} {Γ} A (wk {Γ} B))} {u = shift (term A)}
  (normal (M.subTy {M.ext Γ B} {Γ} A (wk {Γ} B)))
  (N.normal-renaming fsuc (term A) (normal A))
  (PT.map (λ p → beta-trans (beta-sym p) (beta-path (replace-renaming fsuc (term A))))
    (pullTy-sound (M.wellformed (M.ext Γ B)) (wk {Γ} B) A))

varU-type : {Γ : M.Con} (r : Nat)
  → M.tyOf {M.ext Γ (M.universe {Γ} r)} (C.q {Γ} (M.universe {Γ} r))
    ≡ (zero , M.universe {M.ext Γ (M.universe {Γ} r)} r)
varU-type {Γ} r = C.sndType {M.ext Γ (M.universe {Γ} r)} {Γ}
  {A = M.universe {Γ} r} (M.id {Γ = M.ext Γ (M.universe {Γ} r)})
  ∙ cong (λ T → zero , T) (L.U-sub {M.ext Γ (M.universe {Γ} r)} {Γ}
    (wk {Γ} (M.universe {Γ} r)) r)

varEl : {Γ : M.Con} (r : Nat) → M.Ty (M.ext Γ (M.universe {Γ} r)) r
varEl {Γ} r = M.El {M.ext Γ (M.universe {Γ} r)} r
  (C.q {Γ} (M.universe {Γ} r)) (varU-type {Γ} r)

varEl-code : {Γ : M.Con} (r : Nat) → term (varEl {Γ} r) ≡ var fzero
varEl-code r = refl

module KClassifier (Γ : M.Con) (a b : Nat) where
  ΓA = M.ext Γ (M.universe {Γ} a)
  ΓAB = M.ext ΓA (M.universe {ΓA} b)
  A₁ : M.Ty ΓAB a
  A₁ = M.subTy {ΓAB} {ΓA} (varEl {Γ} a) (wk {ΓA} (M.universe {ΓA} b))
  Γx = M.ext ΓAB A₁
  B₂ : M.Ty Γx b
  B₂ = M.subTy {Γx} {ΓAB} (varEl {ΓA} b) (wk {ΓAB} A₁)
  A₂ : M.Ty Γx a
  A₂ = M.subTy {Γx} {ΓAB} A₁ (wk {ΓAB} A₁)
  Γy = M.ext Γx B₂
  A₃ : M.Ty Γy a
  A₃ = M.subTy {Γy} {Γx} A₂ (wk {Γx} B₂)

  literal : M.Ty Γ (Native.kRank a b)
  literal = M.Pi {Γ} (M.universe {Γ} a)
    (M.Pi {ΓA} (M.universe {ΓA} b) (M.Pi {ΓAB} A₁ (M.Pi {Γx} B₂ A₃)))

  A₁-code : term A₁ ≡ var (fsuc fzero)
  A₁-code = weaken-code {ΓA} (varEl {Γ} a) (M.universe {ΓA} b)
    ∙ cong shift (varEl-code {Γ} a)
  B₂-code : term B₂ ≡ var (fsuc fzero)
  B₂-code = weaken-code {ΓAB} (varEl {ΓA} b) A₁ ∙ cong shift (varEl-code {ΓA} b)
  A₂-code : term A₂ ≡ var (fsuc (fsuc fzero))
  A₂-code = weaken-code {ΓAB} A₁ A₁ ∙ cong shift A₁-code
  A₃-code : term A₃ ≡ var (fsuc (fsuc (fsuc fzero)))
  A₃-code = weaken-code {Γx} A₂ B₂ ∙ cong shift A₂-code

  agrees : literal ≡ Atoms.KType Γ a b
  agrees = nf-path {Γ = M.context Γ} {A = U (Native.kRank a b)}
    {t = literal} {u = Atoms.KType Γ a b}
    (cong (pi (U a)) (cong (pi (U b)) (cong₂ pi A₁-code (cong₂ pi B₂-code A₃-code))))

  atom : M.TmAt Γ literal
  atom = fst (Atoms.K Γ a b) , snd (Atoms.K Γ a b)
    ∙ cong {A = M.Ty Γ (Native.kRank a b)} {B = λ _ → M.RankedTy Γ}
        (λ T → Native.kRank a b , T) (sym agrees)

module PClassifier (Γ : M.Con) (a b : Nat) where
  ΓA = M.ext Γ (M.universe {Γ} a)
  family : M.Ty ΓA (suc a)
  family = M.Pi {ΓA} (varEl {Γ} a)
    (M.universe {M.ext ΓA (varEl {Γ} a)} b)
  ΓB = M.ext ΓA family

  literal : M.Ty Γ (suc (suc a))
  literal = M.Pi {Γ} (M.universe {Γ} a)
    (M.Pi {ΓA} family (M.universe {ΓB} (max (suc a) b)))

  agrees : literal ≡ Atoms.PType Γ a b
  agrees = nf-path {Γ = M.context Γ} {A = U (suc (suc a))}
    {t = literal} {u = Atoms.PType Γ a b} refl

  atom : M.TmAt Γ literal
  atom = fst (Atoms.P Γ a b) , snd (Atoms.P Γ a b)
    ∙ cong {A = M.Ty Γ (suc (suc a))} {B = λ _ → M.RankedTy Γ}
        (λ T → suc (suc a) , T) (sym agrees)
