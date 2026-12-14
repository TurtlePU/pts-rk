{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleApplyInstance where

-- The finite two-variable operator with independently typed input programs.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralDoubleApply as Double
import NativeLiteralProgramSubstitution as Action
import NativeTyping as N
import NativeSubstitution as Sub
import NativeSubstitutionExtension as Env
import NativeAlgebra as A
import NativeConfluence as Conf
import NativeLeibniz as L
import BoundedReduction as R

record Forward (target : N.Term zero) : Set where
  constructor forward-program
  field
    code : P.Code zero
    typed : P.Typed N.empty code
    forward : R.Steps (P.expand code) target

record Convertible (target : N.Term zero) : Set where
  constructor converted-program
  field
    code : P.Code zero
    typed : P.Typed N.empty code
    beta : N.Beta (P.expand code) target

module Targets (u a b c : Nat) (X A B C f g : N.Term zero) where
  at1 : N.Term zero → N.Term 1
  at1 t = R.app (R.shift t) (R.var fzero)
  at2 : N.Term zero → N.Term 2
  at2 t = R.app (R.app (R.shift (R.shift t)) (R.var (fsuc fzero))) (R.var fzero)
  at3 : N.Term zero → N.Term 3
  at3 t = R.app (R.app (R.app (R.shift (R.shift (R.shift t)))
    (R.var (fsuc (fsuc fzero)))) (R.var (fsuc fzero))) (R.var fzero)
  B-type = R.pi X (R.pi (at1 A) (R.U b))
  C-type = R.pi X (R.pi (at1 A) (R.pi (at2 B) (R.U c)))
  f-type = R.pi X (R.pi (at1 A) (R.pi (at2 B) (at3 C)))
  g-type = R.pi X (R.pi (at1 A) (at2 B))
  hc = R.lam X (R.pi (at1 A) (R.pi (at2 B) (R.U c)))
  hf = R.lam X (R.pi (at1 A) (R.pi (at2 B) (at3 C)))
  hg = R.lam X (R.pi (at1 A) (at2 B))
  normal = R.lam X (R.lam (at1 A) (R.app (at2 f) (at2 g)))
  classifier = R.pi X (R.pi (at1 A) (R.app (at2 C) (at2 g)))
  record Typing : Set where
    constructor native-inputs
    field
      hX : N.Typ N.empty X (R.U u)
      hA : N.Typ N.empty A (L.arrow X (R.U a))
      hB : N.Typ N.empty B B-type
      hC : N.Typ N.empty C C-type
      f-typed : N.Typ N.empty f f-type
      g-typed : N.Typ N.empty g g-type
  σ : Fin 6 → N.Term zero
  σ i = R.caseFin i g (λ j → R.caseFin j f (λ k → R.caseFin k C
    (λ l → R.caseFin l B (λ m → R.caseFin m A (λ n → R.caseFin n X (λ ()))))))
  valid : Typing → Sub.TypedSub (Double.Template.Γ u a b c) N.empty σ
  valid h i =
    A.fin-cases (λ i → N.Typ N.empty (σ i) (R.replace σ (N.lookup (Double.Template.Γ u a b c) i))) i (Typing.g-typed h)
    (λ j → A.fin-cases (λ j → N.Typ N.empty (σ (fsuc j)) (R.replace σ (N.lookup (Double.Template.Γ u a b c) (fsuc j)))) j (Typing.f-typed h)
      (λ k → A.fin-cases (λ k → N.Typ N.empty (σ (fsuc (fsuc k))) (R.replace σ (N.lookup (Double.Template.Γ u a b c) (fsuc (fsuc k))))) k (Typing.hC h)
        (λ l → A.fin-cases (λ l → N.Typ N.empty (σ (fsuc (fsuc (fsuc l)))) (R.replace σ (N.lookup (Double.Template.Γ u a b c) (fsuc (fsuc (fsuc l)))))) l (Typing.hB h)
          (λ m → A.fin-cases (λ m → N.Typ N.empty (σ (fsuc (fsuc (fsuc (fsuc m))))) (R.replace σ (N.lookup (Double.Template.Γ u a b c) (fsuc (fsuc (fsuc (fsuc m))))))) m (Typing.hA h)
            (λ n → A.fin-cases (λ n → N.Typ N.empty (σ (fsuc (fsuc (fsuc (fsuc (fsuc n)))))) (R.replace σ (N.lookup (Double.Template.Γ u a b c) (fsuc (fsuc (fsuc (fsuc (fsuc n)))))))) n (Typing.hX h) (λ ()))))))

  private
    σ0 : Fin zero → N.Term zero
    σ0 ()
    σ1 = Env.cons σ0 X
    σ2 = Env.cons σ1 A
    σ3 = Env.cons σ2 B
    σ4 = Env.cons σ3 C
    v0 : Sub.TypedSub N.empty N.empty σ0
    v0 ()
    v1 : N.Typ N.empty X (R.U u) → Sub.TypedSub (Double.Template.Γ1 u a b c) N.empty σ1
    v1 hX = Env.typed-cons {Γ = N.empty} {σ = σ0} v0 hX
    v2 : N.Typ N.empty X (R.U u) → N.Typ N.empty A (L.arrow X (R.U a))
      → Sub.TypedSub (Double.Template.Γ2 u a b c) N.empty σ2
    v2 hX hA = Env.typed-cons {Γ = Double.Template.Γ1 u a b c} {σ = σ1} (v1 hX) hA
    v3 : N.Typ N.empty X (R.U u) → N.Typ N.empty A (L.arrow X (R.U a))
      → N.Typ N.empty B B-type → Sub.TypedSub (Double.Template.Γ3 u a b c) N.empty σ3
    v3 hX hA hB = Env.typed-cons {Γ = Double.Template.Γ2 u a b c} {σ = σ2} (v2 hX hA) hB
    v4 : N.Typ N.empty X (R.U u) → N.Typ N.empty A (L.arrow X (R.U a))
      → N.Typ N.empty B B-type → N.Typ N.empty C C-type
      → Sub.TypedSub (Double.Template.Γ4 u a b c) N.empty σ4
    v4 hX hA hB hC = Env.typed-cons {Γ = Double.Template.Γ3 u a b c} {σ = σ3} (v3 hX hA hB) hC
  B-sorted : N.Typ N.empty X (R.U u) → N.Typ N.empty A (L.arrow X (R.U a))
    → N.Typ N.empty B-type (R.U (max (suc u) (suc a)))
  B-sorted hX hA = Sub.typed-replace {Γ = Double.Template.Γ2 u a b c} {Δ = N.empty} (v2 hX hA)
    (N.product (N.lookup-var (fsuc fzero))
      (L.arrow-sorted (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe b)))
  C-sorted : N.Typ N.empty X (R.U u) → N.Typ N.empty A (L.arrow X (R.U a))
    → N.Typ N.empty B B-type
    → N.Typ N.empty C-type (R.U (max (suc u) (max (suc a) (suc b))))
  C-sorted hX hA hB = Sub.typed-replace {Γ = Double.Template.Γ3 u a b c} {Δ = N.empty} (v3 hX hA hB)
    (N.product (N.lookup-var (fsuc (fsuc fzero)))
      (N.product (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
        (N.product (N.application (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)) (N.universe c))))
  f-sorted : N.Typ N.empty X (R.U u) → N.Typ N.empty A (L.arrow X (R.U a))
    → N.Typ N.empty B B-type → N.Typ N.empty C C-type
    → N.Typ N.empty f-type (R.U (max (suc u) (max (suc a) (max (suc b) c))))
  f-sorted hX hA hB hC = Sub.typed-replace {Γ = Double.Template.Γ4 u a b c} {Δ = N.empty} (v4 hX hA hB hC)
    (N.product (N.lookup-var (fsuc (fsuc (fsuc fzero))))
      (N.product (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var fzero))
        (N.product (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))
          (N.application (N.application (N.application (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc (fsuc fzero)))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)))))
  g-sorted : N.Typ N.empty X (R.U u) → N.Typ N.empty A (L.arrow X (R.U a))
    → N.Typ N.empty B B-type
    → N.Typ N.empty g-type (R.U (max (suc u) (max (suc a) b)))
  g-sorted hX hA hB = Sub.typed-replace {Γ = Double.Template.Γ3 u a b c} {Δ = N.empty} (v3 hX hA hB)
    (N.product (N.lookup-var (fsuc (fsuc fzero)))
      (N.product (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
        (N.application (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))

module Instance (u a b c : Nat) (X A B C f g : N.Term zero)
  (native : Targets.Typing u a b c X A B C f g)
  (pX : Forward X) (pA : Forward A) (pB : Forward B)
  (pC : Forward C) (pf : Forward f) (pg : Forward g)
  (Hc : Convertible (Targets.hc u a b c X A B C f g))
  (Hf : Convertible (Targets.hf u a b c X A B C f g))
  (Hg : Convertible (Targets.hg u a b c X A B C f g)) where
  private
    σ = Targets.σ u a b c X A B C f g
    valid = Targets.valid u a b c X A B C f g native
    θ : Fin 9 → P.Code zero
    θ i = R.caseFin i (Convertible.code Hg) (λ j → R.caseFin j (Convertible.code Hf)
      (λ k → R.caseFin k (Convertible.code Hc) (λ l → R.caseFin l (Forward.code pg)
        (λ m → R.caseFin m (Forward.code pf) (λ n → R.caseFin n (Forward.code pC)
          (λ o → R.caseFin o (Forward.code pB) (λ p → R.caseFin p (Forward.code pA)
            (λ q → R.caseFin q (Forward.code pX) (λ ())))))))))
    typed-slots : (i : Fin 9) → P.Typed N.empty (θ i)
    typed-slots i =
      A.fin-cases (λ i → P.Typed N.empty (θ i)) i (Convertible.typed Hg)
      (λ j → A.fin-cases (λ j → P.Typed N.empty (θ (fsuc j))) j (Convertible.typed Hf)
        (λ k → A.fin-cases (λ k → P.Typed N.empty (θ (fsuc (fsuc k)))) k (Convertible.typed Hc)
          (λ l → A.fin-cases (λ l → P.Typed N.empty (θ (fsuc (fsuc (fsuc l))))) l (Forward.typed pg)
            (λ m → A.fin-cases (λ m → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc m)))))) m (Forward.typed pf)
              (λ n → A.fin-cases (λ n → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc (fsuc n))))))) n (Forward.typed pC)
                (λ o → A.fin-cases (λ o → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc o)))))))) o (Forward.typed pB)
                  (λ p → A.fin-cases (λ p → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc p))))))))) p (Forward.typed pA)
                    (λ q → A.fin-cases (λ q → P.Typed N.empty (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc q)))))))))) q (Forward.typed pX) (λ ())))))))))
    inputs : (i : Fin 6) → R.Steps (P.expand (θ (fsuc (fsuc (fsuc i))))) (σ i)
    inputs i =
      A.fin-cases (λ i → R.Steps (P.expand (θ (fsuc (fsuc (fsuc i))))) (σ i)) i (Forward.forward pg)
      (λ j → A.fin-cases (λ j → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc j)))))) (σ (fsuc j))) j (Forward.forward pf)
        (λ k → A.fin-cases (λ k → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc (fsuc k))))))) (σ (fsuc (fsuc k)))) k (Forward.forward pC)
          (λ l → A.fin-cases (λ l → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc l)))))))) (σ (fsuc (fsuc (fsuc l))))) l (Forward.forward pB)
            (λ m → A.fin-cases (λ m → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc m))))))))) (σ (fsuc (fsuc (fsuc (fsuc m)))))) m (Forward.forward pA)
              (λ n → A.fin-cases (λ n → R.Steps (P.expand (θ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc n)))))))))) (σ (fsuc (fsuc (fsuc (fsuc (fsuc n))))))) n (Forward.forward pX) (λ ()))))))
    input-index : (i : Fin 6) → Double.Template.ρ u a b c (fsuc (fsuc (fsuc i))) ≡ R.var i
    input-index i =
      A.fin-cases (λ i → Double.Template.ρ u a b c (fsuc (fsuc (fsuc i))) ≡ R.var i) i (refl)
      (λ j → A.fin-cases (λ j → Double.Template.ρ u a b c (fsuc (fsuc (fsuc (fsuc j)))) ≡ R.var (fsuc j)) j (refl)
        (λ k → A.fin-cases (λ k → Double.Template.ρ u a b c (fsuc (fsuc (fsuc (fsuc (fsuc k))))) ≡ R.var (fsuc (fsuc k))) k (refl)
          (λ l → A.fin-cases (λ l → Double.Template.ρ u a b c (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc l)))))) ≡ R.var (fsuc (fsuc (fsuc l)))) l (refl)
            (λ m → A.fin-cases (λ m → Double.Template.ρ u a b c (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc m))))))) ≡ R.var (fsuc (fsuc (fsuc (fsuc m))))) m (refl)
              (λ n → A.fin-cases (λ n → Double.Template.ρ u a b c (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc n)))))))) ≡ R.var (fsuc (fsuc (fsuc (fsuc (fsuc n)))))) n (refl) (λ ()))))))
    betas : (i : Fin 9) → N.Beta (P.expand (θ i)) (R.replace σ (Double.Template.ρ u a b c i))
    betas i = A.fin-cases (λ i → N.Beta (P.expand (θ i)) (R.replace σ (Double.Template.ρ u a b c i))) i
      (Convertible.beta Hg)
      (λ j → A.fin-cases (λ j → N.Beta (P.expand (θ (fsuc j))) (R.replace σ (Double.Template.ρ u a b c (fsuc j)))) j
        (Convertible.beta Hf)
        (λ k → A.fin-cases (λ k → N.Beta (P.expand (θ (fsuc (fsuc k))))
          (R.replace σ (Double.Template.ρ u a b c (fsuc (fsuc k))))) k
          (Convertible.beta Hc)
          (λ l → subst (N.Beta (P.expand (θ (fsuc (fsuc (fsuc l))))))
            (cong (R.replace σ) (sym (input-index l))) (Conf.steps-beta (inputs l)))))
  code : P.Code zero
  code = Action.replace θ (Double.Template.Q.code u a b c)
  classifier = Targets.classifier u a b c X A B C f g
  normal = Targets.normal u a b c X A B C f g
  typed : N.Typ N.empty (P.expand code) classifier
  typed = Double.CloseConverted.typed u a b c σ valid θ typed-slots betas inputs
  forward : R.Steps (P.expand code) normal
  forward = Double.CloseConverted.forward u a b c σ valid θ typed-slots betas inputs
