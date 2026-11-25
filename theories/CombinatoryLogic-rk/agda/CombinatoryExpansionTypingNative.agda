{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryExpansionTypingNative where

-- Exact soundness and serialization of the independent six-rule proof
-- certificates. The target is the original typing judgment throughout.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CombinatoryExpansionTyping as C
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import BoundedReduction as R
private variable n m : Nat

context : C.Context n → N.Context n
context C.empty = N.empty
context (C.extend Γ A) = N.extend (context Γ) A

quote-context : N.Context n → C.Context n
quote-context N.empty = C.empty
quote-context (N.extend Γ A) = C.extend (quote-context Γ) A

lookup : (Γ : C.Context n) (i : Fin n) → C.lookup Γ i ≡ N.lookup (context Γ) i
lookup C.empty ()
lookup (C.extend Γ A) i = St.fin-cases
  (λ i → C.lookup (C.extend Γ A) i ≡ N.lookup (context (C.extend Γ A)) i)
  i refl (λ j → cong R.shift (lookup Γ j))
quote-lookup : (Γ : N.Context n) (i : Fin n) → N.lookup Γ i ≡ C.lookup (quote-context Γ) i
quote-lookup N.empty ()
quote-lookup (N.extend Γ A) i = St.fin-cases
  (λ i → N.lookup (N.extend Γ A) i ≡ C.lookup (quote-context (N.extend Γ A)) i)
  i refl (λ j → cong R.shift (quote-lookup Γ j))

sound-equality : {t u : C.Shape n} → C.Equal t u → N.Beta t u
sound-equality C.reflexivity = N.beta-refl
sound-equality (C.step p) = N.beta-step p
sound-equality (C.symmetry p) = N.beta-sym (sound-equality p)
sound-equality (C.transitivity p q) = N.beta-trans (sound-equality p) (sound-equality q)

quote-equality : {t u : C.Shape n} → N.Beta t u → C.Equal t u
quote-equality N.beta-refl = C.reflexivity
quote-equality (N.beta-step p) = C.step p
quote-equality (N.beta-sym p) = C.symmetry (quote-equality p)
quote-equality (N.beta-trans p q) = C.transitivity (quote-equality p) (quote-equality q)

sound : {Γ : C.Context n} {t A : C.Shape n} → C.Typing Γ t A → N.Typ (context Γ) t A
sound (C.universe i) = N.universe i
sound (C.product p q) = N.product (sound p) (sound q)
sound {Γ = Γ} (C.free i) = subst (N.Typ (context Γ) (R.var i)) (sym (lookup Γ i)) (N.lookup-var i)
sound (C.function p q) = N.abstraction (sound p) (sound q)
sound (C.application p q) = N.application (sound p) (sound q)
sound (C.conversion p q e) = N.conversion (sound p) (sound q) (sound-equality e)

serialize : {Γ : N.Context n} {t A : C.Shape n} → N.Typ Γ t A → C.Typing (quote-context Γ) t A
serialize (N.universe i) = C.universe i
serialize (N.product p q) = C.product (serialize p) (serialize q)
serialize {Γ = Γ} (N.lookup-var i) = subst (C.Typing (quote-context Γ) (R.var i))
  (sym (quote-lookup Γ i)) (C.free i)
serialize (N.abstraction p q) = C.function (serialize p) (serialize q)
serialize (N.application p q) = C.application (serialize p) (serialize q)
serialize (N.conversion p q e) = C.conversion (serialize p) (serialize q) (quote-equality e)

sound-wf : {Γ : C.Context n} → C.WellFormed Γ → N.WellFormed (context Γ)
sound-wf C.empty = N.wf-empty
sound-wf (C.extend p q) = N.wf-extend (sound-wf p) (sound q)
quote-wf : {Γ : N.Context n} → N.WellFormed Γ → C.WellFormed (quote-context Γ)
quote-wf N.wf-empty = C.empty
quote-wf (N.wf-extend p q) = C.extend (quote-wf p) (serialize q)


context-retract : (Γ : N.Context n) → context (quote-context Γ) ≡ Γ
context-retract N.empty = refl
context-retract (N.extend Γ A) = cong (λ Δ → N.extend Δ A) (context-retract Γ)
certificate-retract : (Γ : C.Context n) → quote-context (context Γ) ≡ Γ
certificate-retract C.empty = refl
certificate-retract (C.extend Γ A) = cong (λ Δ → C.extend Δ A) (certificate-retract Γ)

sound-sub : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m}
  → C.Substitution Γ Δ σ → Sub.TypedSub (context Δ) (context Γ) (C.at σ)
sound-sub C.nil ()
sound-sub {Γ = Γ} (C.cons {Δ = Δ} {A = A} {σ = σ} {t = t} ps pt) i = St.fin-cases
  (λ i → N.Typ (context Γ) (C.at (C.cons t σ) i)
    (R.replace (C.at (C.cons t σ)) (N.lookup (N.extend (context Δ) A) i))) i
  (subst (N.Typ (context Γ) t) (sym (Algebra.replace-rename fsuc (C.at (C.cons t σ)) A)) (sound pt))
  (λ j → subst (N.Typ (context Γ) (C.at σ j))
    (sym (Algebra.replace-rename fsuc (C.at (C.cons t σ)) (N.lookup (context Δ) j))) (sound-sub ps j))

images : (Fin m → C.Shape n) → C.Images n m
images {m = zero} σ = C.nil
images {m = suc m} σ = C.cons (σ fzero) (images (λ i → σ (fsuc i)))
at-images : (σ : Fin m → C.Shape n) (i : Fin m) → C.at (images σ) i ≡ σ i
at-images {m = zero} σ ()
at-images {m = suc m} σ i = St.fin-cases
  (λ i → C.at (images σ) i ≡ σ i) i refl (λ j → at-images (λ k → σ (fsuc k)) j)

serialize-sub : {Γ : N.Context n} (Δ : N.Context m) (σ : Fin m → C.Shape n)
  → Sub.TypedSub Δ Γ σ → C.Substitution (quote-context Γ) (quote-context Δ) (images σ)
serialize-sub N.empty σ p = C.nil
serialize-sub {Γ = Γ} (N.extend Δ A) σ p = C.cons
  (serialize-sub Δ (λ i → σ (fsuc i))
    (λ i → subst (N.Typ Γ (σ (fsuc i))) (Algebra.replace-rename fsuc σ (N.lookup Δ i)) (p (fsuc i))))
  (serialize (subst (N.Typ Γ (σ fzero))
    (Algebra.replace-rename fsuc σ A
      ∙ Algebra.replace-cong (λ i → σ (fsuc i)) (C.at (images (λ i → σ (fsuc i))))
        (λ i → sym (at-images (λ j → σ (fsuc j)) i)) A) (p fzero)))
