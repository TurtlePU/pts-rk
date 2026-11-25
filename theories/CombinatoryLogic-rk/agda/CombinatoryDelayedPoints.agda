{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedPoints where

-- Constructive admissibility in the unchanged independent certificates.
-- Product/application, which use the actual annotated compiler, are kept
-- in a separate module with their ordinary Readout dependency explicit.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedOpening as Opening
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedEvaluation as Eval
open import CombinatoryDelayedCertificates
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicEquality as Eq
import CombinatoryIntrinsicActions as Action
import CombinatoryIntrinsicIdentity as Identity
import CombinatoryExpansionTyping as E
import CombinatoryExpansionSubstitutions as Sub
import CombinatoryExpansionActions as RawAction
import CombinatoryDelayedDataLaws as Data
import BoundedReduction as Raw
private module Code = A.Syntax A.CatalogueAtom
private variable n m l : Nat

tabulate-variables : (m : Nat) (ρ : Fin m → Fin n)
  → Eval.tabulate m (λ i → Code.var (ρ i)) ≡ Identity.identity-images-from m ρ
tabulate-variables zero ρ = refl
tabulate-variables (suc m) ρ = cong (C.cons (Code.var (ρ fzero)))
  (tabulate-variables m (λ i → ρ (fsuc i)))

map-agrees : (σ : Fin m → Code.Code n) (τ : C.Images m l)
  → Eval.map σ τ ≡ Action.map σ τ
map-agrees σ C.nil = refl
map-agrees σ (C.cons t τ) = cong (C.cons (Opening.replace σ t)) (map-agrees σ τ)

context-extend : {Γ : D.Context n} {a : Nat} {A : D.Type n}
  → Good Γ → Form Γ a A → Good (D.Context.extend Γ a A)
context-extend g p = C.extend g (C.Form.coherent p) (C.Form.sorted p)

type-universe : {Γ : D.Context n} → Good Γ → (r : Nat) → Form Γ zero (D.Type.universe r)
type-universe g r = C.form g (C.universe r) (E.universe r)

term-universe : {Γ : D.Context n} → Good Γ → (r : Nat)
  → Has Γ (D.Term.universe r) zero (D.Type.universe zero)
term-universe {Γ = Γ} g r = C.has (type-universe {Γ = Γ} g zero) (C.universe r) (E.universe r)

type-decode : {Γ : D.Context n} {r : Nat} {t : D.Term n}
  → Has Γ t zero (D.Type.universe r) → Form Γ r (D.Type.decode r t)
type-decode p = C.form (C.Form.good (C.Has.classifier p)) (C.Has.coherent p) (C.Has.typed p)

type-action : {Γ : D.Context n} {Δ : D.Context m} {r : Nat} {A : D.Type m} {σ : D.Substitution n m}
  → Form Δ r A → Sub Γ Δ σ → Form Γ r (D.Type.action Δ A σ)
type-action p q = Action.form q p

term-action : {Γ : D.Context n} {Δ : D.Context m} {r : Nat} {A : D.Type m}
  {t : D.Term m} {σ : D.Substitution n m}
  → Has Δ t r A → Sub Γ Δ σ → Has Γ (D.Term.action Δ t σ) r (D.Type.action Δ A σ)
term-action p q = Action.term q p

sub-empty : {Γ : D.Context n} → Good Γ → Sub Γ D.empty-context (D.Substitution.empty Γ)
sub-empty g = C.sub g C.empty C.nil E.nil

sub-identity : {Γ : D.Context n} → Good Γ → Sub Γ Γ (D.Substitution.identity Γ)
sub-identity {n} {Γ} g = subst (C.Sub (Eval.context Γ) (Eval.context Γ))
  (sym (tabulate-variables n (λ i → i))) (Identity.identity-certificate g)

replace-shift : (t : E.Shape n) → Raw.replace (λ i → Raw.var (fsuc i)) t ≡ Raw.shift t
replace-shift t = sym (Sub.replace-rename fsuc Raw.var t) ∙ Sub.replace-id (Raw.shift t)

weaken-data-expanded : (n : Nat)
  → C.images (Eval.tabulate n (λ i → Code.var (fsuc i)))
    ≡ Sub.images n (λ i → Raw.var (fsuc i))
weaken-data-expanded n = cong C.images (tabulate-variables n fsuc) ∙ Identity.expanded n fsuc

sub-weakening : {Γ : D.Context n} {r : Nat} {A : D.Type n}
  → Form Γ r A → Sub (D.Context.extend Γ r A) Γ (D.Substitution.weakening Γ r A)
sub-weakening {n} {Γ} {r} {A} p =
  C.sub (context-extend {Γ = Γ} {a = r} {A = A} (C.Form.good p) p) (C.Form.good p)
    (subst (C.CoherentImages (C.extend (Eval.context Γ) r (Eval.type-in Γ A)))
      (sym (tabulate-variables n fsuc))
      (Identity.coherent (C.extend (Eval.context Γ) r (Eval.type-in Γ A)) n fsuc))
    (subst (E.Substitution (E.extend (C.context (Eval.context Γ)) (C.expand (Eval.type-in Γ A)))
      (C.context (Eval.context Γ))) (sym (weaken-data-expanded n))
      (Sub.certify (C.context (Eval.context Γ)) (λ i → Raw.var (fsuc i))
        (λ i → subst (E.Typing (E.extend (C.context (Eval.context Γ)) (C.expand (Eval.type-in Γ A)))
          (Raw.var (fsuc i))) (sym (replace-shift (E.lookup (C.context (Eval.context Γ)) i))) (E.free (fsuc i)))))

weak-code-expanded : (t : Code.Code n)
  → C.expand (Opening.replace (C.at (Eval.tabulate n (λ i → Code.var (fsuc i)))) t)
      ≡ Raw.shift (C.expand t)
weak-code-expanded {n} t = Action.expand-replace _ t
  ∙ Sub.replace-cong _ _ (λ i → cong C.expand (Data.tabulate-at n (λ i → Code.var (fsuc i)) i)) (C.expand t)
  ∙ replace-shift (C.expand t)

term-newest : {Γ : D.Context n} {r : Nat} {A : D.Type n}
  → Form Γ r A
  → Has (D.Context.extend Γ r A) D.Term.newest r
      (D.Type.action Γ A (D.Substitution.weakening Γ r A))
term-newest {Γ = Γ} {r} {A} p =
  C.has (Action.form (sub-weakening {Γ = Γ} {r = r} {A = A} p) p) (C.free fzero)
    (subst (E.Typing (E.extend (C.context (Eval.context Γ)) (C.expand (Eval.type-in Γ A))) (Raw.var fzero))
      (sym (weak-code-expanded (Eval.type-in Γ A))) (E.free fzero))

sub-pair : {Γ : D.Context n} {Δ : D.Context m} {r : Nat} {A : D.Type m}
  {σ : D.Substitution n m} {t : D.Term n}
  → Sub Γ Δ σ → Form Δ r A → Has Γ t r (D.Type.action Δ A σ)
  → Sub Γ (D.Context.extend Δ r A) (D.Substitution.pair r A σ t)
sub-pair {Γ = Γ} {Δ} {r} {A} {σ} {t} p q h =
  C.sub (C.Sub.domain p) (context-extend {Γ = Δ} {a = r} {A = A} (C.Sub.codomain p) q)
    (C.cons (C.Has.coherent h) (C.Sub.coherent p))
    (E.cons (C.Sub.typed p)
      (subst (E.Typing (C.context (Eval.context Γ)) (C.expand (Eval.term-in Γ t)))
        (Action.expand-replace (C.at (Eval.substitution-in Γ σ)) (Eval.type-in Δ A)
          ∙ Sub.replace-cong (λ i → C.expand (C.at (Eval.substitution-in Γ σ) i))
            (E.at (C.images (Eval.substitution-in Γ σ)))
            (λ i → sym (Action.images-at (Eval.substitution-in Γ σ) i)) (C.expand (Eval.type-in Δ A)))
        (C.Has.typed h)))

sub-compose : {Γ : D.Context n} {Δ : D.Context m} {Θ : D.Context l}
  {σ : D.Substitution n m} {τ : D.Substitution m l}
  → Sub Γ Δ σ → Sub Δ Θ τ → Sub Γ Θ (D.Substitution.compose Δ σ τ)
sub-compose {Γ = Γ} {Δ} {Θ} {σ} {τ} p q =
  subst (C.Sub (Eval.context Γ) (Eval.context Θ))
    (sym (map-agrees (C.at (Eval.substitution-in Γ σ)) (Eval.substitution-in Δ τ)))
    (Action.composition q p)

term-convert : {Γ : D.Context n} {a b : Nat} {A B : D.Type n} {t : D.Term n}
  → Has Γ t a A → TypeEq Γ a A b B → Has Γ t b B
term-convert p e = C.has (Eq.Type.right e) (C.Has.coherent p)
  (E.conversion (C.Has.typed p) (C.Form.sorted (Eq.Type.right e)) (Eq.Type.equal e))
