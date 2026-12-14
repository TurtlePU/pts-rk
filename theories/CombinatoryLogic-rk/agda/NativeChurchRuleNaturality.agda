{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRuleNaturality where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import ChurchRuleSyntax as Rule
import NativeChurchRuleMethods as M
import NativeChurchRuleApplication as Apply
import NativeChurchPatterns as P
import NativeChurchTree as Tree
import NativeAlgebra as A
import NativeLeibniz as L
import NativeTyping as N
import BoundedReduction as R
private variable m n k : Nat

lift : (k : Nat) → (Fin m → Fin n) → Fin (M.scope k m) → Fin (M.scope k n)
lift zero ρ = ρ
lift (suc k) ρ = R.liftRenaming (lift k ρ)

shift : (k : Nat) (ρ : Fin m → Fin n) (t : N.Term m)
  → R.rename (lift k ρ) (M.shift k t) ≡ M.shift k (R.rename ρ t)
shift zero ρ t = refl
shift (suc k) ρ t = A.rename-shift (lift k ρ) (M.shift k t) ∙ cong R.shift (shift k ρ t)

slot : (k : Nat) (ρ : Fin m → Fin n) (i : Fin k) → lift k ρ (M.slot i) ≡ M.slot i
slot zero ρ ()
slot (suc k) ρ i = St.fin-cases (λ i → lift (suc k) ρ (M.slot i) ≡ M.slot i) i refl
  (λ j → cong fsuc (slot k ρ j))

pattern-rename : (ρ : Fin m → Fin n) (r : Nat) (σ : Fin k → N.Term m) (p : Rule.Pattern k)
  → R.rename ρ (P.compile r σ p) ≡ P.compile r (λ i → R.rename ρ (σ i)) p
pattern-rename ρ r σ p = sym (A.replace-renaming ρ (P.compile r σ p))
  ∙ P.substitution (λ i → R.var (ρ i)) r σ p
  ∙ cong (λ τ → P.compile r τ p) (funExt (λ i → A.replace-renaming ρ (σ i)))

arrows : (ρ : Fin m → Fin n) (k : Nat) (As : Fin k → N.Term m) (Z : N.Term m)
  → R.rename ρ (M.arrows k As Z) ≡ M.arrows k (λ i → R.rename ρ (As i)) (R.rename ρ Z)
arrows ρ zero As Z = refl
arrows ρ (suc k) As Z = L.arrow-rename ρ (As fzero) (M.arrows k (λ i → As (fsuc i)) Z)
  ∙ cong (L.arrow (R.rename ρ (As fzero))) (arrows ρ k (λ i → As (fsuc i)) Z)

quantify : (ρ : Fin m → Fin n) (r k : Nat) (B : N.Term (M.scope k m))
  → R.rename ρ (M.quantify r k B) ≡ M.quantify r k (R.rename (lift k ρ) B)
quantify ρ r zero B = refl
quantify ρ r (suc k) B = quantify ρ r k (R.pi (Tree.code-type r) B)

assertion : (ρ : Fin m → Fin n) (r k : Nat) (P : N.Term m) (p : Rule.Pattern k)
  → R.rename (lift k ρ) (M.assertion r k P p) ≡ M.assertion r k (R.rename ρ P) p
assertion ρ r k P p = cong₂ R.app (shift k ρ P)
  (pattern-rename (lift k ρ) r (λ i → R.var (M.slot i)) p
    ∙ cong (λ σ → P.compile r σ p) (funExt (λ i → cong R.var (slot k ρ i))))

method : (ρ : Fin m → Fin n) (r : Nat) (schema : Rule.Rule) (P : N.Term m)
  → R.rename ρ (M.method r schema P) ≡ M.method r schema (R.rename ρ P)
method ρ r schema P = quantify ρ r (Rule.variables schema) _
  ∙ cong (M.quantify r (Rule.variables schema))
      (arrows (lift (Rule.variables schema) ρ) (Rule.premises schema)
        (λ i → M.assertion r (Rule.variables schema) P (Rule.premise schema i))
        (M.assertion r (Rule.variables schema) P (Rule.conclusion schema))
        ∙ cong₂ (M.arrows (Rule.premises schema))
            (funExt (λ i → assertion ρ r (Rule.variables schema) P (Rule.premise schema i)))
            (assertion ρ r (Rule.variables schema) P (Rule.conclusion schema)))

lift-sub : (k : Nat) → (Fin m → N.Term n) → Fin (M.scope k m) → N.Term (M.scope k n)
lift-sub zero σ = σ
lift-sub (suc k) σ = R.liftSubstitution (lift-sub k σ)

shift-sub : (k : Nat) (σ : Fin m → N.Term n) (t : N.Term m)
  → R.replace (lift-sub k σ) (M.shift k t) ≡ M.shift k (R.replace σ t)
shift-sub zero σ t = refl
shift-sub (suc k) σ t = A.replace-shift (lift-sub k σ) (M.shift k t)
  ∙ cong R.shift (shift-sub k σ t)

slot-sub : (k : Nat) (σ : Fin m → N.Term n) (i : Fin k)
  → lift-sub k σ (M.slot i) ≡ R.var (M.slot i)
slot-sub zero σ ()
slot-sub (suc k) σ i = St.fin-cases
  (λ i → lift-sub (suc k) σ (M.slot i) ≡ R.var (M.slot i)) i refl
  (λ j → cong R.shift (slot-sub k σ j))

quantify-sub : (σ : Fin m → N.Term n) (r k : Nat) (B : N.Term (M.scope k m))
  → R.replace σ (M.quantify r k B) ≡ M.quantify r k (R.replace (lift-sub k σ) B)
quantify-sub σ r zero B = refl
quantify-sub σ r (suc k) B = quantify-sub σ r k (R.pi (Tree.code-type r) B)

assertion-sub : (σ : Fin m → N.Term n) (r k : Nat) (P : N.Term m) (p : Rule.Pattern k)
  → R.replace (lift-sub k σ) (M.assertion r k P p) ≡ M.assertion r k (R.replace σ P) p
assertion-sub σ r k P p = cong₂ R.app (shift-sub k σ P)
  (P.substitution (lift-sub k σ) r (λ i → R.var (M.slot i)) p
    ∙ cong (λ τ → P.compile r τ p) (funExt (slot-sub k σ)))

method-sub : (σ : Fin m → N.Term n) (r : Nat) (schema : Rule.Rule) (P : N.Term m)
  → R.replace σ (M.method r schema P) ≡ M.method r schema (R.replace σ P)
method-sub σ r schema P = quantify-sub σ r (Rule.variables schema) _
  ∙ cong (M.quantify r (Rule.variables schema))
      (Apply.arrows-replace (lift-sub (Rule.variables schema) σ) (Rule.premises schema)
        (λ i → M.assertion r (Rule.variables schema) P (Rule.premise schema i))
        (M.assertion r (Rule.variables schema) P (Rule.conclusion schema))
        ∙ cong₂ (M.arrows (Rule.premises schema))
            (funExt (λ i → assertion-sub σ r (Rule.variables schema) P (Rule.premise schema i)))
            (assertion-sub σ r (Rule.variables schema) P (Rule.conclusion schema)))
