{-# OPTIONS --cubical --safe --guardedness #-}
module DependentCombinatoryReadback where

-- Native proof laws for direct symbolic readback. The computational kernel
-- remains DependentCombinatoryMachine; native lambda syntax occurs here only
-- in simulation conclusions. No generic function eta rule is used.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as Raw
import NativeTyping as Native
import NativeAlgebra as Algebra
import NativeConfluence as Confluence
open import DependentCombinatoryMachine
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.List using ([]; _∷_)

private
  variable
    n m : Nat

record Exposure (t : Code n) : Set where
  constructor exposed
  field
    domain : Native.Term n
    body : Native.Term (suc n)
    reaches : Raw.Steps (expand t) (Raw.lam domain body)
open Exposure public

-- Each accepted case corresponds to an ACTUAL unsaturated fixed atom.
-- Saturated P is handled by product-sound; variables are never eta-expanded.
expose : (sp : Spine n) → Maybe (Exposure (rebuild sp))
expose (named (k a b) []) = just (exposed _ _ Raw.done)
expose (named (k a b) (A ∷ [])) = just (exposed _ _ (Raw.next Raw.beta Raw.done))
expose (named (k a b) (A ∷ B ∷ [])) = just (exposed _ _
  (Raw.next (Raw.app-left Raw.beta) (Raw.next Raw.beta Raw.done)))
expose (named (k a b) (A ∷ B ∷ x ∷ [])) = just (exposed _ _
  (Raw.next (Raw.app-left (Raw.app-left Raw.beta))
    (Raw.next (Raw.app-left Raw.beta) (Raw.next Raw.beta Raw.done))))
expose (named (s a b c) []) = just (exposed _ _ Raw.done)
expose (named (s a b c) (A ∷ [])) = just (exposed _ _ (Raw.next Raw.beta Raw.done))
expose (named (s a b c) (A ∷ B ∷ [])) = just (exposed _ _
  (Raw.next (Raw.app-left Raw.beta) (Raw.next Raw.beta Raw.done)))
expose (named (s a b c) (A ∷ B ∷ C ∷ [])) = just (exposed _ _
  (Raw.next (Raw.app-left (Raw.app-left Raw.beta))
    (Raw.next (Raw.app-left Raw.beta) (Raw.next Raw.beta Raw.done))))
expose (named (s a b c) (A ∷ B ∷ C ∷ f ∷ [])) = just (exposed _ _
  (Raw.next (Raw.app-left (Raw.app-left (Raw.app-left Raw.beta)))
    (Raw.next (Raw.app-left (Raw.app-left Raw.beta))
      (Raw.next (Raw.app-left Raw.beta) (Raw.next Raw.beta Raw.done)))))
expose (named (s a b c) (A ∷ B ∷ C ∷ f ∷ g ∷ [])) = just (exposed _ _
  (Raw.next (Raw.app-left (Raw.app-left (Raw.app-left (Raw.app-left Raw.beta))))
    (Raw.next (Raw.app-left (Raw.app-left (Raw.app-left Raw.beta)))
      (Raw.next (Raw.app-left (Raw.app-left Raw.beta))
        (Raw.next (Raw.app-left Raw.beta) (Raw.next Raw.beta Raw.done))))))
expose (named (p a b) []) = just (exposed _ _ Raw.done)
expose (named (p a b) (A ∷ [])) = just (exposed _ _ (Raw.next Raw.beta Raw.done))
expose _ = nothing

rename-steps : (ρ : Fin m → Fin n) {t u : Native.Term m}
  → Raw.Steps t u → Raw.Steps (Raw.rename ρ t) (Raw.rename ρ u)
rename-steps ρ Raw.done = Raw.done
rename-steps ρ (Raw.next q qs) = Raw.next (Algebra.step-rename ρ q) (rename-steps ρ qs)

opening-identity : (b : Native.Term (suc n))
  → Raw.substitute (Raw.rename (Raw.liftRenaming fsuc) b) (Raw.var fzero) ≡ b
opening-identity b = Algebra.replace-rename (Raw.liftRenaming fsuc)
  (Raw.single (Raw.var fzero)) b
  ∙ Algebra.replace-cong _ Raw.var
      (λ i → Algebra.fin-cases
        (λ i → Raw.single (Raw.var fzero) (Raw.liftRenaming fsuc i) ≡ Raw.var i)
        i refl (λ j → refl)) b
  ∙ Algebra.replace-id b

open-sound : {t : Code n} (e : Exposure t)
  → Raw.Steps (expand (open-family t)) (body e)
open-sound {t = t} e = subst
  (λ v → Raw.Steps (Raw.app v (Raw.var fzero)) (body e))
  (sym (expand-rename fsuc t))
  (Raw.steps-trans
    (Raw.steps-app (rename-steps fsuc (reaches e)) Raw.done)
    (subst (Raw.Steps _) (opening-identity (body e)) (Raw.next Raw.beta Raw.done)))

-- Once the opened body has been normalized directly, beta congruence permits
-- its deterministic bracket compilation to replace this semantic lambda.
-- The required annotation is the original exposed domain, not an erased one.
reclose-sound : {t : Code n} (e : Exposure t) {u : Code (suc n)}
  → Raw.Steps (expand (open-family t)) (expand u)
  → Native.Beta (expand t) (Raw.lam (domain e) (expand u))
reclose-sound e proof = Native.beta-trans (Confluence.steps-beta (reaches e))
  (Algebra.beta-lam Native.beta-refl
    (Native.beta-trans (Native.beta-sym (Confluence.steps-beta (open-sound e)))
      (Confluence.steps-beta proof)))

open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty using (rec)

private
  is-function : Kind → Bool
  is-function function = true
  is-function product = false
  is-function neutral = false
  is-function reducible = false
  is-function invalid = false

  is-just : {A : Set} → Maybe A → Bool
  is-just nothing = false
  is-just (just _) = true

  selected : {A : Set} (x : Maybe A) → is-just x ≡ true → A
  selected nothing q = rec (false≢true q)
  selected (just x) q = x

expose-complete : (sp : Spine n) → classify sp ≡ function → is-just (expose sp) ≡ true
expose-complete (named (k a b) []) q = refl
expose-complete (named (k a b) (_ ∷ [])) q = refl
expose-complete (named (k a b) (_ ∷ _ ∷ [])) q = refl
expose-complete (named (k a b) (_ ∷ _ ∷ _ ∷ [])) q = refl
expose-complete (named (k a b) (_ ∷ _ ∷ _ ∷ _ ∷ args)) q =
  rec (false≢true (cong is-function q))
expose-complete (named (s a b c) []) q = refl
expose-complete (named (s a b c) (_ ∷ [])) q = refl
expose-complete (named (s a b c) (_ ∷ _ ∷ [])) q = refl
expose-complete (named (s a b c) (_ ∷ _ ∷ _ ∷ [])) q = refl
expose-complete (named (s a b c) (_ ∷ _ ∷ _ ∷ _ ∷ [])) q = refl
expose-complete (named (s a b c) (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ [])) q = refl
expose-complete (named (s a b c) (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ args)) q =
  rec (false≢true (cong is-function q))
expose-complete (named (p a b) []) q = refl
expose-complete (named (p a b) (_ ∷ [])) q = refl
expose-complete (named (p a b) (_ ∷ _ ∷ [])) q =
  rec (false≢true (cong is-function q))
expose-complete (named (p a b) (_ ∷ _ ∷ _ ∷ args)) q =
  rec (false≢true (cong is-function q))
expose-complete (named (universe i) []) q = rec (false≢true (cong is-function q))
expose-complete (named (universe i) (_ ∷ args)) q = rec (false≢true (cong is-function q))
expose-complete (neutral x args) q = rec (false≢true (cong is-function q))

function-exposure : (sp : Spine n) → classify sp ≡ function → Exposure (rebuild sp)
function-exposure sp q = selected (expose sp) (expose-complete sp q)

k-domain-computes : (a b : Nat)
  → domain (function-exposure {n = n} (named (k a b) []) refl) ≡ Raw.U a
k-domain-computes a b = refl

p-domain-computes : (a b : Nat) (A : Code n)
  → domain (function-exposure (named (p a b) (A ∷ [])) refl)
    ≡ Raw.pi (expand A) (Raw.U b)
p-domain-computes a b A = refl
