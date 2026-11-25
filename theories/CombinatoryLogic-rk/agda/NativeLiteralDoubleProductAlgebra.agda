{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleProductAlgebra where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralDoubleKApply as K
import NativeLiteralDoubleVaryingAlgebra as V
import NativeLiteralDoubleMap as Map
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeTyping as N
import NativeAlgebra as A
import NativeLiteralConstantDomain as CD
import BoundedReduction as R

module Shape {n : Nat} (a b d e : Nat) (D : N.Term n) where
  r = max (suc d) e
  private module Q = V.Shape {n} a b (suc d) zero
  B = K.map₂ a b (At.subject (At.I6 d e)) D
  value : N.Term n
  value = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (R.U r))
  C = Q.normal B value
  F = K.map₂ a b (At.subject (At.P1 d e)) D
  f-source = Map.output a b (At.subject (At.P3 d e r)) D
  f-target = Q.f-type B C
  c-source = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.pi (V.at₂ B) (R.U zero)))
  c-target = Q.c-type B zero
  g-source = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.pi (V.at₂ D) (R.U e)))
  g-target = Q.g-type B
  hf-source = K.fold₂ a b (K.map₂ a b (At.subject (At.P3 d e r)) D)
  hf-target = Q.hf B C
  hc-source = K.fold₂ a b (K.map₂ a b (At.subject (At.P3 d e zero)) D)
  hc-target = Q.hc B zero
  hg-source = K.fold₂ a b B
  hg-target = Q.hg B
  source : N.Term n → N.Term n
  source f = Q.apply₂ F f
  target : N.Term n → N.Term n
  target f = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.pi (V.at₂ D) (R.app (R.shift (V.at₂ f)) (R.var fzero))))

module Natural (a b d e : Nat) where
  private module Q = V.Natural a b (suc d) zero
  B : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.B a b d e D) ≡ Shape.B a b d e (R.replace σ D)
  B σ D = Q.map-head σ (At.I6 d e) D
  C : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.C a b d e D) ≡ Shape.C a b d e (R.replace σ D)
  C σ D = Q.normal σ (Shape.B a b d e D) (Shape.value a b d e D)
    ∙ cong (λ q → V.Shape.normal a b (suc d) zero q (Shape.value a b d e (R.replace σ D))) (B σ D)
  f-source : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.f-source a b d e D) ≡ Shape.f-source a b d e (R.replace σ D)
  f-source σ D = K.output-replace σ a b (At.subject (At.P3 d e (max (suc d) e))) D
  f-target : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.f-target a b d e D) ≡ Shape.f-target a b d e (R.replace σ D)
  f-target σ D = Q.f-type σ (Shape.B a b d e D) (Shape.C a b d e D)
    ∙ cong₂ (V.Shape.f-type a b (suc d) zero) (B σ D) (C σ D)
  c-source : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.c-source a b d e D) ≡ Shape.c-source a b d e (R.replace σ D)
  c-source σ D = cong (R.pi (R.U a)) (cong (R.pi (R.pi (R.var fzero) (R.U b)))
    (cong (λ q → R.pi q (R.U zero)) (Q.at₂-replace σ (Shape.B a b d e D) ∙ cong V.at₂ (B σ D))))
  c-target : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.c-target a b d e D) ≡ Shape.c-target a b d e (R.replace σ D)
  c-target σ D = Q.c-type σ (Shape.B a b d e D) zero
    ∙ cong (λ q → V.Shape.c-type a b (suc d) zero q zero) (B σ D)
  g-source : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.g-source a b d e D) ≡ Shape.g-source a b d e (R.replace σ D)
  g-source σ D = cong (R.pi (R.U a)) (cong (R.pi (R.pi (R.var fzero) (R.U b)))
    (cong (λ q → R.pi q (R.U e)) (Q.at₂-replace σ D)))
  g-target : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.g-target a b d e D) ≡ Shape.g-target a b d e (R.replace σ D)
  g-target σ D = Q.g-type σ (Shape.B a b d e D) ∙ cong (V.Shape.g-type a b (suc d) zero) (B σ D)
  folded : ∀ {m n} (σ : Fin m → N.Term n) h (D : N.Term m)
    → R.replace σ (K.fold₂ a b (K.map₂ a b (At.subject h) D))
      ≡ K.fold₂ a b (K.map₂ a b (At.subject h) (R.replace σ D))
  folded σ h D = K.fold₂-replace σ a b (K.map₂ a b (At.subject h) D)
    ∙ cong (K.fold₂ a b) (Q.map-head σ h D)
  hf-source : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.hf-source a b d e D) ≡ Shape.hf-source a b d e (R.replace σ D)
  hf-source σ D = folded σ (At.P3 d e (max (suc d) e)) D
  hf-target : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.hf-target a b d e D) ≡ Shape.hf-target a b d e (R.replace σ D)
  hf-target σ D = Q.hf σ (Shape.B a b d e D) (Shape.C a b d e D)
    ∙ cong₂ (V.Shape.hf a b (suc d) zero) (B σ D) (C σ D)
  hc-source : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.hc-source a b d e D) ≡ Shape.hc-source a b d e (R.replace σ D)
  hc-source σ D = folded σ (At.P3 d e zero) D
  hc-target : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.hc-target a b d e D) ≡ Shape.hc-target a b d e (R.replace σ D)
  hc-target σ D = Q.hc σ (Shape.B a b d e D) zero
    ∙ cong (λ q → V.Shape.hc a b (suc d) zero q zero) (B σ D)
  hg-source : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.hg-source a b d e D) ≡ Shape.hg-source a b d e (R.replace σ D)
  hg-source σ D = folded σ (At.I6 d e) D
  hg-target : ∀ {m n} (σ : Fin m → N.Term n) (D : N.Term m)
    → R.replace σ (Shape.hg-target a b d e D) ≡ Shape.hg-target a b d e (R.replace σ D)
  hg-target σ D = Q.hg σ (Shape.B a b d e D) ∙ cong (V.Shape.hg a b (suc d) zero) (B σ D)
  source : ∀ {m n} (σ : Fin m → N.Term n) (D f : N.Term m)
    → R.replace σ (Shape.source a b d e D f) ≡ Shape.source a b d e (R.replace σ D) (R.replace σ f)
  source σ D f = Q.apply₂ σ (Shape.F a b d e D) f
    ∙ cong (λ q → V.Shape.apply₂ a b (suc d) zero q (R.replace σ f)) (Q.map-head σ (At.P1 d e) D)
  target : ∀ {m n} (σ : Fin m → N.Term n) (D f : N.Term m)
    → R.replace σ (Shape.target a b d e D f) ≡ Shape.target a b d e (R.replace σ D) (R.replace σ f)
  target σ D f = cong (R.lam (R.U a)) (cong (R.lam (R.pi (R.var fzero) (R.U b)))
    (cong₂ R.pi (Q.at₂-replace σ D)
      (cong (λ h → R.app h (R.var fzero))
        (A.replace-shift (R.liftSubstitution (R.liftSubstitution σ)) (V.at₂ f) ∙ cong R.shift (Q.at₂-replace σ f)))))

module Laws (a b d e : Nat) (D : N.Term zero) where
  c : N.Beta (Shape.c-source a b d e D) (Shape.c-target a b d e D)
  c = subst2 N.Beta (Natural.c-source a b d e (R.single D) (R.var fzero))
    (Natural.c-target a b d e (R.single D) (R.var fzero))
    (A.beta-replace (R.single D) (CD.beta-rounds 16 {T = Shape.c-source a b d e (R.var fzero)}
      {V = Shape.c-target a b d e (R.var fzero)} refl))
  f : N.Beta (Shape.f-source a b d e D) (Shape.f-target a b d e D)
  f = subst2 N.Beta (Natural.f-source a b d e (R.single D) (R.var fzero))
    (Natural.f-target a b d e (R.single D) (R.var fzero))
    (A.beta-replace (R.single D) (CD.beta-rounds 16 {T = Shape.f-source a b d e (R.var fzero)}
      {V = Shape.f-target a b d e (R.var fzero)} refl))
  g : N.Beta (Shape.g-source a b d e D) (Shape.g-target a b d e D)
  g = subst2 N.Beta (Natural.g-source a b d e (R.single D) (R.var fzero))
    (Natural.g-target a b d e (R.single D) (R.var fzero))
    (A.beta-replace (R.single D) (CD.beta-rounds 16 {T = Shape.g-source a b d e (R.var fzero)}
      {V = Shape.g-target a b d e (R.var fzero)} refl))
  hf : N.Beta (Shape.hf-source a b d e D) (Shape.hf-target a b d e D)
  hf = subst2 N.Beta (Natural.hf-source a b d e (R.single D) (R.var fzero))
    (Natural.hf-target a b d e (R.single D) (R.var fzero))
    (A.beta-replace (R.single D) (CD.beta-rounds 16 {T = Shape.hf-source a b d e (R.var fzero)}
      {V = Shape.hf-target a b d e (R.var fzero)} refl))
  hc : N.Beta (Shape.hc-source a b d e D) (Shape.hc-target a b d e D)
  hc = subst2 N.Beta (Natural.hc-source a b d e (R.single D) (R.var fzero))
    (Natural.hc-target a b d e (R.single D) (R.var fzero))
    (A.beta-replace (R.single D) (CD.beta-rounds 16 {T = Shape.hc-source a b d e (R.var fzero)}
      {V = Shape.hc-target a b d e (R.var fzero)} refl))
  hg : N.Beta (Shape.hg-source a b d e D) (Shape.hg-target a b d e D)
  hg = subst2 N.Beta (Natural.hg-source a b d e (R.single D) (R.var fzero))
    (Natural.hg-target a b d e (R.single D) (R.var fzero))
    (A.beta-replace (R.single D) (CD.beta-rounds 16 {T = Shape.hg-source a b d e (R.var fzero)}
      {V = Shape.hg-target a b d e (R.var fzero)} refl))
  forward : (f : N.Term zero) → R.Steps (Shape.source a b d e D f) (Shape.target a b d e D f)
  forward f = subst2 R.Steps (Natural.source a b d e σ x y) (Natural.target a b d e σ x y)
    (Action.steps σ (R.rounds-sound 16 (Shape.source a b d e x y)))
    where
    σ : Fin 2 → N.Term zero
    σ i = R.caseFin i f (λ j → R.caseFin j D (λ ()))
    x y : N.Term 2
    x = R.var (fsuc fzero)
    y = R.var fzero
