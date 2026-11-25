{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedDataLaws where

-- Literal interpreted-data equations for finite substitution operations.
-- These equations hold for arbitrary raw fields in bounded valid contexts;
-- no decoded-syntax or no-junk hypothesis is used.
open import PTSPrelude
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryRawExpansionData as Raw
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as L
import CombinatoryBoundedContexts as B
import CombinatoryBoundedAlgebra as M
open import FiniteSyntax using (fsuc)
private variable n : Nat

Env : A.Terms → Raw.Environment n → Raw.Environment n
Env σ ν i = Raw.read ν (L.at σ i)
compose-read : (ν : Raw.Environment n) (σ τ : A.Terms) (i : Nat)
  → Raw.read ν (L.at (M.compose σ τ) i) ≡ Raw.read (Env σ ν) (L.at τ i)
compose-read ν σ τ i = cong (Raw.read ν) (B.at-map (Raw.replace (L.at σ)) refl τ i)
  ∙ Raw.read-replacement ν (L.at σ) (L.at τ i)

PathSub : B.Context → A.Terms → A.Terms → Set
PathSub c σ τ = ∀ {n} (Γ : E.Context n) (ν : Raw.Environment n) → B.Valid Γ ν c
  → (i : Nat) → Raw.read ν (L.at σ i) ≡ Raw.read ν (L.at τ i)
PathTerm : B.Context → Raw.Term → Raw.Term → Set
PathTerm c t u = ∀ {n} (Γ : E.Context n) (ν : Raw.Environment n) → B.Valid Γ ν c
  → Raw.read ν t ≡ Raw.read ν u
sub-equal : ∀ {c σ τ} → PathSub c σ τ → M.SubEqual c σ τ
sub-equal p Γ ν v i = subst (E.Equal _) (p Γ ν v i) E.reflexivity
term-equal : ∀ {c t u} → PathTerm c t u → B.Equal c t u
term-equal p Γ ν v = subst (E.Equal _) (p Γ ν v) E.reflexivity

identity-left : (c d : B.Context) (σ : A.Terms) → B.Sub c d (L.at σ)
  → PathSub c (M.compose σ (M.id d)) σ
identity-left c d σ h Γ ν v i = compose-read ν σ (M.id d) i
  ∙ B.identity-read d Γ (Env σ ν) (h Γ ν v) i
identity-right : (c : B.Context) (σ : A.Terms) → PathSub c (M.compose (M.id c) σ) σ
identity-right c σ Γ ν v i = compose-read ν (M.id c) σ i
  ∙ Raw.read-cong _ ν (B.identity-read c Γ ν v) (L.at σ i)
associativity : (c : B.Context) (σ τ υ : A.Terms)
  → PathSub c (M.compose (M.compose σ τ) υ) (M.compose σ (M.compose τ υ))
associativity c σ τ υ Γ ν v i = compose-read ν (M.compose σ τ) υ i
  ∙ Raw.read-cong _ _ (compose-read ν σ τ) (L.at υ i)
  ∙ sym (compose-read ν σ (M.compose τ υ) i ∙ compose-read (Env σ ν) τ υ i)
empty-unique : (c : B.Context) (σ : A.Terms) → B.Sub c B.empty (L.at σ) → PathSub c σ A.nil
empty-unique c σ h Γ ν v i = h Γ ν v i

action-identity : (c : B.Context) (t : Raw.Term) → PathTerm c (Raw.replace (L.at (M.id c)) t) t
action-identity c t Γ ν v = B.identity-value c t Γ ν v
action-compose : (c : B.Context) (σ τ : A.Terms) (t : Raw.Term)
  → PathTerm c (Raw.replace (L.at σ) (Raw.replace (L.at τ) t)) (Raw.replace (L.at (M.compose σ τ)) t)
action-compose c σ τ t Γ ν v = Raw.read-replacement ν (L.at σ) (Raw.replace (L.at τ) t)
  ∙ Raw.read-replacement (Env σ ν) (L.at τ) t
  ∙ sym (Raw.read-cong _ _ (compose-read ν σ τ) t)
  ∙ sym (Raw.read-replacement ν (L.at (M.compose σ τ)) t)

lift-images : B.Context → A.Terms → A.Terms
lift-images c σ = A.cons (Raw.free zero) (M.compose (M.weak c) σ)
lift-read : (c : B.Context) (a : Nat) (A : Raw.Term) (σ : A.Terms)
  (Γ : E.Context n) (ν : Raw.Environment n) → B.Valid Γ ν c → (i : Nat)
  → Env (lift-images c σ) (Raw.lift ν) i ≡ Raw.lift (Env σ ν) i
lift-read c a A σ Γ ν v zero = refl
lift-read c a A σ Γ ν v (suc i) = compose-read (Raw.lift ν) (M.weak c) σ i
  ∙ Raw.read-cong _ (λ j → R.shift (ν j))
      (B.weak-read c a A (E.extend Γ (Raw.read ν A)) (Raw.lift ν) (B.valid-lift Γ ν c a A v)) (L.at σ i)
  ∙ sym (Raw.read-rename fsuc ν (L.at σ i))
product-action : (c : B.Context) (a : Nat) (A C : Raw.Term) (σ : A.Terms)
  → PathTerm c (Raw.replace (L.at σ) (Raw.product A C))
      (Raw.product (Raw.replace (L.at σ) A) (Raw.replace (L.at (lift-images c σ)) C))
product-action c a A C σ Γ ν v = cong (R.pi (Raw.read ν (Raw.replace (L.at σ) A)))
  (Raw.read-replacement (Raw.lift ν) (Raw.liftTerms (L.at σ)) C
    ∙ Raw.read-cong _ _ (Raw.lift-replacement ν (L.at σ)) C
    ∙ sym (Raw.read-cong _ _ (lift-read c a A σ Γ ν v) C)
    ∙ sym (Raw.read-replacement (Raw.lift ν) (L.at (lift-images c σ)) C))
application-action : (c : B.Context) (σ : A.Terms) (f x : Raw.Term)
  → PathTerm c (Raw.replace (L.at σ) (Raw.application f x))
      (Raw.application (Raw.replace (L.at σ) f) (Raw.replace (L.at σ) x))
application-action c σ f x Γ ν v = refl

weakening-pair : (c d : B.Context) (a : Nat) (A t : Raw.Term) (σ : A.Terms)
  → B.Sub c (B.extend d a A) (L.at (A.cons t σ))
  → PathSub c (M.compose (A.cons t σ) (M.weak d)) σ
weakening-pair c d a A t σ h Γ ν v i = compose-read ν (A.cons t σ) (M.weak d) i
  ∙ B.weak-read d a A Γ (Env (A.cons t σ) ν) (h Γ ν v) i
newest-pair : (c : B.Context) (t : Raw.Term) (σ : A.Terms)
  → PathTerm c (Raw.replace (L.at (A.cons t σ)) (Raw.free zero)) t
newest-pair c t σ Γ ν v = refl
pair-eta : (c d : B.Context) (a : Nat) (A : Raw.Term) (σ : A.Terms)
  → B.Sub c (B.extend d a A) (L.at σ)
  → PathSub c (A.cons (Raw.replace (L.at σ) (Raw.free zero)) (M.compose σ (M.weak d))) σ
pair-eta c d a A σ h Γ ν v zero = refl
pair-eta c d a A σ h Γ ν v (suc i) = compose-read ν σ (M.weak d) i
  ∙ B.weak-read d a A Γ (Env σ ν) (h Γ ν v) i
pair-compose : (c : B.Context) (σ τ : A.Terms) (t : Raw.Term)
  → PathSub c (M.compose σ (A.cons t τ))
      (A.cons (Raw.replace (L.at σ) t) (M.compose σ τ))
pair-compose c σ τ t Γ ν v zero = refl
pair-compose c σ τ t Γ ν v (suc i) = refl
