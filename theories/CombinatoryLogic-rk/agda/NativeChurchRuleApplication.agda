{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRuleApplication where

-- Actual application of the universally quantified finite constructor methods.
-- The parameter tuple is ordinary native data; all dependent substitutions are
-- derived with the original application and conversion rules.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import ChurchRuleSyntax as Rule
import NativeChurchRuleMethods as Method
import NativeChurchPatterns as Pattern
import NativeChurchTree as Tree
import CombinatoryDataTree as Data
import NativeTyping as N
import NativeAlgebra as A
import NativeSubstitution as Sub
import NativeLeibniz as L
import BoundedReduction as R
open Method using (scope; context; shift; slot)
private variable n k q : Nat

fill : (k : Nat) → (Fin k → N.Term n) → Fin (scope k n) → N.Term n
fill zero xs i = R.var i
fill (suc k) xs i = R.caseFin i (xs fzero) (fill k (λ j → xs (fsuc j)))

fill-slot : (k : Nat) (xs : Fin k → N.Term n) (i : Fin k) → fill k xs (slot i) ≡ xs i
fill-slot zero xs ()
fill-slot (suc k) xs i = St.fin-cases (λ i → fill (suc k) xs (slot i) ≡ xs i) i refl
  (λ j → fill-slot k (λ z → xs (fsuc z)) j)

fill-shift : (k : Nat) (xs : Fin k → N.Term n) (t : N.Term n)
  → R.replace (fill k xs) (shift k t) ≡ t
fill-shift zero xs t = A.replace-id t
fill-shift (suc k) xs t = A.replace-rename fsuc (fill (suc k) xs) (shift k t)
  ∙ fill-shift k (λ j → xs (fsuc j)) t

fill-step : (σ : Fin k → N.Term n) (x : N.Term n) (t : N.Term (suc k))
  → R.substitute (R.replace (R.liftSubstitution σ) t) x
    ≡ R.replace (λ i → R.caseFin i x σ) t
fill-step σ x t = A.replace-compose (R.liftSubstitution σ) (R.single x) t
  ∙ A.replace-cong _ _ (λ i → St.fin-cases
      (λ i → R.substitute (R.liftSubstitution σ i) x ≡ R.caseFin i x σ) i refl
      (λ j → A.substitute-shift (σ j) x)) t

parameters : (k : Nat) → N.Term n → (Fin k → N.Term n) → N.Term n
parameters zero f xs = f
parameters (suc k) f xs = R.app (parameters k f (λ j → xs (fsuc j))) (xs fzero)

parameters-typed : {Γ : N.Context n} (r k : Nat) {B : N.Term (scope k n)}
  {f : N.Term n} (xs : Fin k → N.Term n)
  → N.Typ Γ f (Method.quantify r k B)
  → ((i : Fin k) → N.Typ Γ (xs i) (Tree.code-type r))
  → N.Typ Γ (parameters k f xs) (R.replace (fill k xs) B)
parameters-typed {Γ = Γ} r zero {B} xs hf hs = subst (N.Typ Γ _) (sym (A.replace-id B)) hf
parameters-typed {Γ = Γ} r (suc k) {B} xs hf hs = subst (N.Typ Γ _)
  (fill-step (fill k (λ i → xs (fsuc i))) (xs fzero) B)
  (N.application (parameters-typed r k (λ i → xs (fsuc i)) hf (λ i → hs (fsuc i))) (hs fzero))

arrows-replace : {m : Nat} (σ : Fin m → N.Term n) (k : Nat)
  (As : Fin k → N.Term m) (Z : N.Term m)
  → R.replace σ (Method.arrows k As Z)
    ≡ Method.arrows k (λ i → R.replace σ (As i)) (R.replace σ Z)
arrows-replace σ zero As Z = refl
arrows-replace σ (suc k) As Z = L.arrow-replace σ (As fzero) (Method.arrows k (λ i → As (fsuc i)) Z)
  ∙ cong (L.arrow (R.replace σ (As fzero))) (arrows-replace σ k (λ i → As (fsuc i)) Z)

assertion-fill : (r k : Nat) (P : N.Term n) (xs : Fin k → N.Term n) (p : Rule.Pattern k)
  → R.replace (fill k xs) (Method.assertion r k P p) ≡ R.app P (Pattern.compile r xs p)
assertion-fill r k P xs p = cong₂ R.app (fill-shift k xs P)
  (Pattern.substitution (fill k xs) r (λ i → R.var (slot i)) p
    ∙ cong (λ σ → Pattern.compile r σ p) (funExt (fill-slot k xs)))

method-instance : (r : Nat) (schema : Rule.Rule) (P : N.Term n)
  (xs : Fin (Rule.variables schema) → N.Term n) → N.Term n
method-instance r schema P xs = Method.arrows (Rule.premises schema)
  (λ i → R.app P (Pattern.compile r xs (Rule.premise schema i)))
  (R.app P (Pattern.compile r xs (Rule.conclusion schema)))

method-fill : (r : Nat) (schema : Rule.Rule) (P : N.Term n)
  (xs : Fin (Rule.variables schema) → N.Term n)
  → R.replace (fill (Rule.variables schema) xs)
      (Method.arrows (Rule.premises schema)
        (λ i → Method.assertion r (Rule.variables schema) P (Rule.premise schema i))
        (Method.assertion r (Rule.variables schema) P (Rule.conclusion schema)))
    ≡ method-instance r schema P xs
method-fill r schema P xs = arrows-replace (fill (Rule.variables schema) xs) (Rule.premises schema)
  (λ i → Method.assertion r (Rule.variables schema) P (Rule.premise schema i))
  (Method.assertion r (Rule.variables schema) P (Rule.conclusion schema))
  ∙ cong₂ (Method.arrows (Rule.premises schema))
      (funExt (λ i → assertion-fill r (Rule.variables schema) P xs (Rule.premise schema i)))
      (assertion-fill r (Rule.variables schema) P xs (Rule.conclusion schema))

method-applied : {Γ : N.Context n} {P f : N.Term n} (r : Nat) (schema : Rule.Rule)
  (xs : Fin (Rule.variables schema) → N.Term n)
  → N.Typ Γ f (Method.method r schema P)
  → ((i : Fin (Rule.variables schema)) → N.Typ Γ (xs i) (Tree.code-type r))
  → N.Typ Γ (parameters (Rule.variables schema) f xs) (method-instance r schema P xs)
method-applied {Γ = Γ} {P} r schema xs hf hs = subst (N.Typ Γ _)
  (method-fill r schema P xs) (parameters-typed r (Rule.variables schema) xs hf hs)

premises : (k : Nat) → N.Term n → (Fin k → N.Term n) → N.Term n
premises zero f xs = f
premises (suc k) f xs = premises k (R.app f (xs fzero)) (λ i → xs (fsuc i))

premises-typed : {Γ : N.Context n} {f Z : N.Term n} (k : Nat)
  (As : Fin k → N.Term n) (xs : Fin k → N.Term n)
  → N.Typ Γ f (Method.arrows k As Z) → ((i : Fin k) → N.Typ Γ (xs i) (As i))
  → N.Typ Γ (premises k f xs) Z
premises-typed zero As xs hf hs = hf
premises-typed (suc k) As xs hf hs = premises-typed k (λ i → As (fsuc i)) (λ i → xs (fsuc i))
  (L.arrow-apply hf (hs fzero)) (λ i → hs (fsuc i))
