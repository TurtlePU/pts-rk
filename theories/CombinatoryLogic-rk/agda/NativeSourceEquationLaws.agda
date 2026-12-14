{-# OPTIONS --cubical --safe --guardedness #-}
module NativeSourceEquationLaws where

-- Target laws for the proposed stronger QIIRT. These are entirely source-free
-- proofs about ordinary native normal carriers and independent literal images.
-- A source fold must separately construct the representation certificates.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatorySourceEquality as E
import CombinatorySourceEqualitySound as Equality
import DependentBracketImages as Image
import NativeTyping as N
import NativeAlgebra as A
import NativeConfluence as Confluence
import NativeInversion as Inversion
import NormalizedInference as I
import NormalizedFamilies as F
import BoundedReduction as R
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)
private variable n m k : Nat

represented-path : {Γ : N.Context m} (σ : Fin n → N.Term m)
  {t u : Image.Code n} (v w : I.Tm Γ)
  → N.Beta (R.replace σ (Image.expand t)) (I.body v)
  → N.Beta (R.replace σ (Image.expand u)) (I.body w)
  → E._≈_ t u → v ≡ w
represented-path σ v w pv pw e = I.tm-path
  (F.normal-equal (I.body-normal v) (I.body-normal w)
    ∣ N.beta-trans (N.beta-sym pv)
        (N.beta-trans (A.beta-replace σ (Equality.sound e)) pw) ∣₁)

literal-image : (σ : Fin n → N.Term m) {D f : Image.Code n} {b : Image.Code (suc n)}
  (A : N.Term m) (body : N.Term (suc m)) (value : N.Term m)
  → Image.Image D f b
  → N.Beta (R.replace σ (Image.expand D)) A
  → N.Beta (R.replace (R.liftSubstitution σ) (Image.expand b)) body
  → N.Beta (R.replace σ (Image.expand f)) value
  → N.Beta value (R.lam A body)
literal-image σ A body value image pD pb pf = N.beta-trans (N.beta-sym pf)
  (N.beta-trans (A.beta-replace σ (Confluence.steps-beta (Image.image-sound image)))
    (A.beta-lam pD pb))

image-path : {Γ : N.Context m} (σ : Fin n → N.Term m) (τ : Fin k → N.Term m)
  {D f : Image.Code n} {E g : Image.Code k}
  {b : Image.Code (suc n)} {c : Image.Code (suc k)}
  (A : N.Term m) (body body′ : N.Term (suc m)) (v w : I.Tm Γ)
  → Image.Image D f b → Image.Image E g c
  → N.Beta (R.replace σ (Image.expand D)) A
  → N.Beta (R.replace τ (Image.expand E)) A
  → N.Beta (R.replace (R.liftSubstitution σ) (Image.expand b)) body
  → N.Beta (R.replace (R.liftSubstitution τ) (Image.expand c)) body′
  → N.Beta (R.replace σ (Image.expand f)) (I.body v)
  → N.Beta (R.replace τ (Image.expand g)) (I.body w)
  → body ≡ body′ → v ≡ w
image-path σ τ A body body′ v w im in′ pD pE pb pc pf pg e = I.tm-path
  (F.normal-equal (I.body-normal v) (I.body-normal w)
    ∣ N.beta-trans (literal-image σ A body (I.body v) im pD pb pf)
        (N.beta-trans (A.beta-lam N.beta-refl (Inversion.beta-path e))
          (N.beta-sym (literal-image τ A body′ (I.body w) in′ pE pc pg))) ∣₁)
