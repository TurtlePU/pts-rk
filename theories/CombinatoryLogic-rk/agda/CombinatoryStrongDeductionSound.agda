{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryStrongDeductionSound where

-- Structural soundness of the independent rules in the ORIGINAL six-rule
-- annotated PTS. Conversion is applied only to already typed raw subjects.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryStrongDeduction as S
import CombinatorySourceEqualitySound as Equality
import CombinatoryNativeAtomTyping as Atom
import CombinatoryAnnotatedBracketProofs as Annotated
import CombinatoryPrefixReannotation as Prefix
import CombinatoryPrefixReannotationErasure as Erasure
import CombinatoryRawBracket as Raw
import CatalogueBasis as Basis
import CatalogueStages as Stages
import DependentBracketImages as Runtime
import NativeCombinators as SKP
import NativeTyping as N
import NativeAlgebra as Algebra
import NativeSubstitution as Substitution
import NativeConfluence as Confluence
import NativeInversion as Inversion
import BoundedReduction as R
open Atom public using (expand)
private variable m n : Nat

expand-rename : (ρ : Fin m → Fin n) (t : S.Code m)
  → expand (S.rename ρ t) ≡ R.rename ρ (expand t)
expand-rename ρ t = cong Runtime.expand (Annotated.erase-rename ρ t)
  ∙ Runtime.expand-rename ρ (Raw.erase t)

context : S.Context n → N.Context n
context S.empty = N.empty
context (S.extend Γ D) = N.extend (context Γ) (expand D)

lookup-exact : (Γ : S.Context n) (i : Fin n)
  → expand (S.lookup Γ i) ≡ N.lookup (context Γ) i
lookup-exact S.empty ()
lookup-exact (S.extend Γ D) i = Stages.fin-cases
  (λ i → expand (S.lookup (S.extend Γ D) i) ≡ N.lookup (context (S.extend Γ D)) i) i
  (expand-rename fsuc D)
  (λ j → expand-rename fsuc (S.lookup Γ j) ∙ cong R.shift (lookup-exact Γ j))

product-exact : (a b : Nat) (D E : S.Code n)
  → expand (S.product-code a b D E)
    ≡ R.app (R.app (SKP.P a b) (expand D)) (expand E)
product-exact a b D E = cong Runtime.expand
  (Erasure.annotated-erase (Prefix.original (Basis.P a b))
    (Prefix.snoc (Prefix.snoc Prefix.empty D) E) (zero , refl))

product-beta : (a b : Nat) (D E : S.Code n)
  → N.Beta (expand (S.product-code a b D E))
    (R.pi (expand D) (R.app (R.shift (expand E)) (R.var fzero)))
product-beta a b D E = N.beta-trans (Inversion.beta-path (product-exact a b D E))
  (Confluence.steps-beta (SKP.P-beta a b (expand D) (expand E)))

sort-family-exact : (a b : Nat) (D : S.Code n)
  → expand (S.sort-family a b D)
    ≡ R.app (R.app (R.app (SKP.K zero a) (R.U zero)) (expand D)) (R.U b)
sort-family-exact a b D = cong Runtime.expand
  (Annotated.constant-erase zero a (S.universe zero) D (S.universe b))

family-type-beta : (a b : Nat) (D : S.Code n)
  → N.Beta (expand (S.family-type a b D)) (R.pi (expand D) (R.U b))
family-type-beta a b D = N.beta-trans (product-beta a zero D (S.sort-family a b D))
  (Algebra.beta-pi N.beta-refl
    (N.beta-trans (Inversion.beta-path (cong (λ E → R.app (R.shift E) (R.var fzero))
      (sort-family-exact a b D)))
      (Confluence.steps-beta (SKP.K-beta zero a (R.U zero) (R.shift (expand D)) (R.U b) (R.var fzero)))))

module Application {Γ : N.Context n} (a b : Nat) (D E f x : S.Code n)
  (hD : N.Typ Γ (expand D) (R.U a))
  (hE : N.Typ Γ (expand E) (expand (S.family-type a b D)))
  (hf : N.Typ Γ (expand f) (expand (S.product-code a b D E)))
  (hx : N.Typ Γ (expand x) (expand D)) where

  family-typed : N.Typ Γ (expand E) (R.pi (expand D) (R.U b))
  family-typed = N.conversion hE (N.product hD (N.universe b)) (family-type-beta a b D)
  opened-typed : N.Typ (N.extend Γ (expand D))
    (R.app (R.shift (expand E)) (R.var fzero)) (R.U b)
  opened-typed = N.application (Substitution.weakening family-typed) (N.lookup-var fzero)
  function-typed : N.Typ Γ (expand f)
    (R.pi (expand D) (R.app (R.shift (expand E)) (R.var fzero)))
  function-typed = N.conversion hf (N.product hD opened-typed) (product-beta a b D E)
  result : N.Typ Γ (expand (S.application a b D E f x))
    (expand (S.family-application a b D E x))
  result = subst (N.Typ Γ (R.app (expand f) (expand x)))
    (cong (λ E → R.app E (expand x)) (Algebra.substitute-shift (expand E) (expand x)))
    (N.application function-typed hx)

sound : {Γ : S.Context n} {t D : S.Code n}
  → S.Typ Γ t D → N.Typ (context Γ) (expand t) (expand D)
sound (S.universe-rule i) = N.universe i
sound {Γ = Γ} (S.atom-rule h) = Atom.atom-typed (context Γ) h
sound {Γ = Γ} (S.variable-rule i) = subst (N.Typ (context Γ) (R.var i))
  (sym (lookup-exact Γ i)) (N.lookup-var i)
sound (S.application-rule {a} {b} {D} {E} {f} {x} hD hE hf hx) =
  Application.result a b D E f x (sound hD) (sound hE) (sound hf) (sound hx)
sound (S.conversion-rule ht hD e) = N.conversion (sound ht) (sound hD) (Equality.sound e)

wellformed : {Γ : S.Context n} → S.WellFormed Γ → N.WellFormed (context Γ)
wellformed S.wf-empty = N.wf-empty
wellformed (S.wf-extend wf hD) = N.wf-extend (wellformed wf) (sound hD)
