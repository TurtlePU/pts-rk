{-# OPTIONS --cubical --safe --guardedness #-}
module DependentCombinatoryAnnotations where

-- Direct S/K/P programs for ten exposed annotations. The two dependent
-- S-family cases deliberately remain absent until their catalogue programs
-- have been supplied. No native lambda is returned by this computation.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as Raw
import NativeTyping as Native
import NativeAlgebra as Algebra
import NativeCombinators as Atom
import NativeConfluence as Confluence
open import DependentCombinatoryMachine
open import DependentCombinatoryReadback
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.List using ([]; _∷_)

private
  variable
    n : Nat

-- The displayed universe is a term of U zero, independently of its label b.
pi-universe : (a b : Nat) → Code n → Code n
pi-universe a b A = P a zero · A · (K zero a · U zero · A · U b)

pi-universe-sound : (a b : Nat) (A : Code n)
  → Raw.Steps (expand (pi-universe a b A)) (Raw.pi (expand A) (Raw.U b))
pi-universe-sound a b A = Raw.steps-trans
  (Atom.P-beta a zero (expand A) (expand (K zero a · U zero · A · U b)))
  (Raw.steps-pi Raw.done
    (Atom.K-beta zero a (Raw.U zero) (Raw.shift (expand A)) (Raw.U b) (Raw.var fzero)))

pi-family-typed : {Γ : Native.Context n} (a b : Nat) (A B : Code n)
  → Native.Typ Γ (expand A) (Raw.U a)
  → Native.Typ Γ (expand B) (Raw.pi (expand A) (Raw.U b))
  → Native.Typ Γ (expand (P a b · A · B)) (Raw.U (max (suc a) b))
pi-family-typed {Γ = Γ} a b A B pA pB = Native.application
  (Native.application (Atom.P-typed Γ a b) pA) pB

pi-universe-typed : {Γ : Native.Context n} (a b : Nat) (A : Code n)
  → Native.Typ Γ (expand A) (Raw.U a)
  → Native.Typ Γ (expand (pi-universe a b A)) (Raw.U (suc a))
pi-universe-typed {Γ = Γ} a b A pA = pi-family-typed a zero A
  (K zero a · U zero · A · U b) pA
  (subst (Native.Typ Γ (expand (K zero a · U zero · A · U b)))
    (cong (λ z → Raw.pi z (Raw.U zero)) (Algebra.substitute-shift (expand A) (Raw.U b)))
    (Native.application (Native.application
      (Native.application (Atom.K-typed Γ zero a) (Native.universe zero)) pA)
      (Native.universe b)))

record Annotation (t : Code n) (e : Exposure t) : Set where
  constructor annotation-code
  field
    code : Code n
    agrees : Native.Beta (expand code) (domain e)

-- The machine's scope index checks all weakening in these programs.
k0 : (a b : Nat)
  → Annotation {n = n} (K a b) (function-exposure (named (k a b) []) refl)
k0 a b = annotation-code (U a) Native.beta-refl

k1 : (a b : Nat) (A : Code n)
  → Annotation _ (function-exposure (named (k a b) (A ∷ [])) refl)
k1 a b A = annotation-code (U b) Native.beta-refl

k2 : (a b : Nat) (A B : Code n)
  → Annotation _ (function-exposure (named (k a b) (A ∷ B ∷ [])) refl)
k2 a b A B = annotation-code A (subst (Native.Beta (expand A))
  (sym (Algebra.substitute-shift (expand A) (expand B))) Native.beta-refl)

k3 : (a b : Nat) (A B x : Code n)
  → Annotation _ (function-exposure (named (k a b) (A ∷ B ∷ x ∷ [])) refl)
k3 a b A B x = annotation-code B (subst (Native.Beta (expand B))
  (sym (Algebra.substitute-shift (expand B) (expand x))) Native.beta-refl)

p0 : (a b : Nat)
  → Annotation {n = n} (P a b) (function-exposure (named (p a b) []) refl)
p0 a b = annotation-code (U a) Native.beta-refl

p1 : (a b : Nat) (A : Code n)
  → Annotation _ (function-exposure (named (p a b) (A ∷ [])) refl)
p1 a b A = annotation-code (pi-universe a b A)
  (Confluence.steps-beta (pi-universe-sound a b A))

s0 : (a b c : Nat)
  → Annotation {n = n} (S a b c) (function-exposure (named (s a b c) []) refl)
s0 a b c = annotation-code (U a) Native.beta-refl

s1 : (a b c : Nat) (A : Code n)
  → Annotation _ (function-exposure (named (s a b c) (A ∷ [])) refl)
s1 a b c A = annotation-code (pi-universe a b A)
  (Confluence.steps-beta (pi-universe-sound a b A))

private
  Scope : Nat → Nat → Nat
  Scope zero n = n
  Scope (suc d) n = suc (Scope d n)

  weaken : (d : Nat) → Native.Term n → Native.Term (Scope d n)
  weaken zero t = t
  weaken (suc d) t = Raw.shift (weaken d t)

  lifts : ∀ {m n} (d : Nat) → (Fin m → Native.Term n)
    → Fin (Scope d m) → Native.Term (Scope d n)
  lifts zero σ = σ
  lifts (suc d) σ = Raw.liftSubstitution (lifts d σ)

  drop : (d : Nat) (t u : Native.Term n)
    → Raw.replace (lifts d (Raw.single u)) (weaken d (Raw.shift t)) ≡ weaken d t
  drop zero t u = Algebra.substitute-shift t u
  drop (suc d) t u = Algebra.replace-shift (lifts d (Raw.single u))
    (weaken d (Raw.shift t)) ∙ cong Raw.shift (drop d t u)

  drop-three : (t u v w : Native.Term n)
    → Raw.substitute
        (Raw.replace (lifts 1 (Raw.single v))
          (Raw.replace (lifts 2 (Raw.single u)) (weaken 3 t))) w ≡ t
  drop-three t u v w = cong (λ z → Raw.substitute
    (Raw.replace (lifts 1 (Raw.single v)) z) w) (drop 2 t u)
    ∙ cong (λ z → Raw.substitute z w) (drop 1 t v)
    ∙ drop zero t w

  s4-domain : (a b c : Nat) (A B C f : Code n)
    → domain (function-exposure (named (s a b c) (A ∷ B ∷ C ∷ f ∷ [])) refl)
      ≡ Raw.pi (expand A) (Raw.app (Raw.shift (expand B)) (Raw.var fzero))
  s4-domain a b c A B C f = cong₂ Raw.pi
    (drop-three (expand A) (expand B) (expand C) (expand f))
    (cong (λ z → Raw.app z (Raw.var fzero))
      (cong (Raw.replace (lifts 1 (Raw.single (expand f)))) (drop 2 (expand B) (expand C))
        ∙ drop 1 (expand B) (expand f)))

s4 : (a b c : Nat) (A B C f : Code n)
  → Annotation _ (function-exposure (named (s a b c) (A ∷ B ∷ C ∷ f ∷ [])) refl)
s4 a b c A B C f = annotation-code (P a b · A · B)
  (subst (Native.Beta (expand (P a b · A · B)))
    (sym (s4-domain a b c A B C f))
    (Confluence.steps-beta (Atom.P-beta a b (expand A) (expand B))))

s5 : (a b c : Nat) (A B C f g : Code n)
  → Annotation _ (function-exposure (named (s a b c) (A ∷ B ∷ C ∷ f ∷ g ∷ [])) refl)
s5 a b c A B C f g = annotation-code A
  (subst (Native.Beta (expand A)) (sym (cong (λ z → Raw.substitute
    (Raw.replace (lifts 1 (Raw.single (expand f)))
      (Raw.replace (lifts 2 (Raw.single (expand C))) z)) (expand g))
        (drop 3 (expand A) (expand B))
    ∙ drop-three (expand A) (expand C) (expand f) (expand g))) Native.beta-refl)

-- A successful observation carries the actual exposure and its annotation
-- agreement together. Failure includes the two presently unsupported S cases.
annotate : (sp : Spine n) → Maybe (Σ (Exposure (rebuild sp)) (Annotation (rebuild sp)))
annotate (named (k a b) []) = just (_ , k0 a b)
annotate (named (k a b) (A ∷ [])) = just (_ , k1 a b A)
annotate (named (k a b) (A ∷ B ∷ [])) = just (_ , k2 a b A B)
annotate (named (k a b) (A ∷ B ∷ x ∷ [])) = just (_ , k3 a b A B x)
annotate (named (p a b) []) = just (_ , p0 a b)
annotate (named (p a b) (A ∷ [])) = just (_ , p1 a b A)
annotate (named (s a b c) []) = just (_ , s0 a b c)
annotate (named (s a b c) (A ∷ [])) = just (_ , s1 a b c A)
annotate (named (s a b c) (A ∷ B ∷ C ∷ f ∷ [])) = just (_ , s4 a b c A B C f)
annotate (named (s a b c) (A ∷ B ∷ C ∷ f ∷ g ∷ [])) = just (_ , s5 a b c A B C f g)
annotate _ = nothing

annotation : Spine n → Maybe (Code n)
annotation sp with annotate sp
... | nothing = nothing
... | just (e , a) = just (Annotation.code a)
