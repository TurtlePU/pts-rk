{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchExistential where

-- Predicative native packaging of a witness with an indexed certificate.
-- Consumption is CPS into an explicitly sorted result.  No dependent
-- projection, eta, parametricity or native no-junk principle is assumed.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as Algebra
import NativeLeibniz as L
import BoundedReduction as R
private variable n m a b : Nat

continuation : N.Term n → N.Term n → N.Term n → N.Term n
continuation A F X = R.pi A (L.arrow (R.app (R.shift F) (R.var fzero)) (R.shift X))
continuation-rank : Nat → Nat → Nat → Nat
continuation-rank a b q = max (suc a) (max (suc b) q)
continuation-sorted : {Γ : N.Context n} {A F X : N.Term n} (q : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ F (R.pi A (R.U b)) → N.Typ Γ X (R.U q)
  → N.Typ Γ (continuation A F X) (R.U (continuation-rank a b q))
continuation-sorted q hA hF hX = N.product hA
  (L.arrow-sorted (N.application (Sub.weakening hF) (N.lookup-var fzero)) (Sub.weakening hX))

continuation-replace : (σ : Fin m → N.Term n) (A F X : N.Term m)
  → R.replace σ (continuation A F X)
    ≡ continuation (R.replace σ A) (R.replace σ F) (R.replace σ X)
continuation-replace σ A F X = cong (R.pi (R.replace σ A))
  (L.arrow-replace (R.liftSubstitution σ) (R.app (R.shift F) (R.var fzero)) (R.shift X)
    ∙ cong₂ L.arrow (cong (λ G → R.app G (R.var fzero)) (Algebra.replace-shift σ F)) (Algebra.replace-shift σ X))
continuation-rename : (ρ : Fin m → Fin n) (A F X : N.Term m)
  → R.rename ρ (continuation A F X)
    ≡ continuation (R.rename ρ A) (R.rename ρ F) (R.rename ρ X)
continuation-rename ρ A F X = cong (R.pi (R.rename ρ A))
  (L.arrow-rename (R.liftRenaming ρ) (R.app (R.shift F) (R.var fzero)) (R.shift X)
    ∙ cong₂ L.arrow (cong (λ G → R.app G (R.var fzero)) (Algebra.rename-shift ρ F)) (Algebra.rename-shift ρ X))

apply-continuation : {Γ : N.Context n} {A F X k x : N.Term n}
  → N.Typ Γ k (continuation A F X) → N.Typ Γ x A
  → N.Typ Γ (R.app k x) (L.arrow (R.app F x) X)
apply-continuation {Γ = Γ} {F = F} {X} {k} {x} hk hx = subst (N.Typ Γ (R.app k x))
  (L.arrow-replace (R.single x) (R.app (R.shift F) (R.var fzero)) (R.shift X)
    ∙ cong₂ L.arrow (cong (λ G → R.app G x) (Algebra.substitute-shift F x)) (Algebra.substitute-shift X x))
  (N.application hk hx)

type : Nat → N.Term n → N.Term n → N.Term n
type q A F = R.pi (R.U q)
  (L.arrow (continuation (R.shift A) (R.shift F) (R.var fzero)) (R.var fzero))
rank : Nat → Nat → Nat → Nat
rank a b q = max 1 (max (suc (continuation-rank a b q)) q)
sorted : {Γ : N.Context n} {A F : N.Term n} (q : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ F (R.pi A (R.U b))
  → N.Typ Γ (type q A F) (R.U (rank a b q))
sorted q hA hF = N.product (N.universe q)
  (L.arrow-sorted (continuation-sorted q (Sub.weakening hA) (Sub.weakening hF) (N.lookup-var fzero))
    (N.lookup-var fzero))

pack : Nat → N.Term n → N.Term n → N.Term n → N.Term n → N.Term n
pack q A F x y = R.lam (R.U q)
  (R.lam (continuation (R.shift A) (R.shift F) (R.var fzero))
    (R.app (R.app (R.var fzero) (R.shift (R.shift x))) (R.shift (R.shift y))))
pack-typed : {Γ : N.Context n} {A F x y : N.Term n} (q : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ F (R.pi A (R.U b))
  → N.Typ Γ x A → N.Typ Γ y (R.app F x)
  → N.Typ Γ (pack q A F x y) (type q A F)
pack-typed {Γ = Γ} {A} {F} {x} {y} q hA hF hx hy = N.abstraction (N.universe q)
  (N.abstraction (continuation-sorted q (Sub.weakening hA) (Sub.weakening hF) (N.lookup-var fzero))
    (L.arrow-apply (apply-continuation hk (Sub.weakening (Sub.weakening hx)))
      (Sub.weakening (Sub.weakening hy))))
  where
  K = continuation (R.shift A) (R.shift F) (R.var fzero)
  Ξ = N.extend (N.extend Γ (R.U q)) K
  hk : N.Typ Ξ (R.var fzero)
    (continuation (R.shift (R.shift A)) (R.shift (R.shift F)) (R.var (fsuc fzero)))
  hk = subst (N.Typ Ξ (R.var fzero))
    (continuation-rename fsuc (R.shift A) (R.shift F) (R.var fzero)) (N.lookup-var fzero)

unpack : N.Term n → N.Term n → N.Term n → N.Term n
unpack p X k = R.app (R.app p X) k
specialized-type : (A F X : N.Term n)
  → R.substitute (L.arrow (continuation (R.shift A) (R.shift F) (R.var fzero)) (R.var fzero)) X
    ≡ L.arrow (continuation A F X) X
specialized-type A F X = L.arrow-replace (R.single X)
  (continuation (R.shift A) (R.shift F) (R.var fzero)) (R.var fzero)
  ∙ cong (λ K → L.arrow K X)
    (continuation-replace (R.single X) (R.shift A) (R.shift F) (R.var fzero)
      ∙ cong₂ (λ B G → continuation B G X) (Algebra.substitute-shift A X) (Algebra.substitute-shift F X))
unpack-typed : {Γ : N.Context n} {A F p X k : N.Term n} (q : Nat)
  → N.Typ Γ p (type q A F) → N.Typ Γ X (R.U q)
  → N.Typ Γ k (continuation A F X) → N.Typ Γ (unpack p X k) X
unpack-typed {Γ = Γ} {A} {F} {p} {X} q hp hX hk = L.arrow-apply
  (subst (N.Typ Γ (R.app p X)) (specialized-type A F X) (N.application hp hX)) hk

unpack-beta : (q : Nat) (A F x y X k : N.Term n)
  → R.Steps (unpack (pack q A F x y) X k) (R.app (R.app k x) y)
unpack-beta q A F x y X k = R.steps-trans (R.steps-app first R.done)
  (subst (R.Steps _) (cong₂ (λ u v → R.app (R.app k u) v)
    (Algebra.substitute-shift x k) (Algebra.substitute-shift y k)) (R.next R.beta R.done))
  where
  K = continuation (R.shift A) (R.shift F) (R.var fzero)
  body = R.app (R.app (R.var fzero) (R.shift (R.shift x))) (R.shift (R.shift y))
  domain : R.substitute K X ≡ continuation A F X
  domain = continuation-replace (R.single X) (R.shift A) (R.shift F) (R.var fzero)
    ∙ cong₂ (λ B G → continuation B G X) (Algebra.substitute-shift A X) (Algebra.substitute-shift F X)
  child : (t : N.Term _) → R.replace (R.liftSubstitution (R.single X)) (R.shift (R.shift t)) ≡ R.shift t
  child t = Algebra.replace-shift (R.single X) (R.shift t) ∙ cong R.shift (Algebra.substitute-shift t X)
  first : R.Steps (R.app (pack q A F x y) X)
    (R.lam (continuation A F X) (R.app (R.app (R.var fzero) (R.shift x)) (R.shift y)))
  first = subst (R.Steps _) (cong₂ R.lam domain (cong₂ (λ u v → R.app (R.app (R.var fzero) u) v) (child x) (child y)))
    (R.next R.beta R.done)

-- A real two-argument native constructor at fixed A/F, accepting arbitrary
-- originally typed witness and certificate inhabitants.
pack-program : (q : Nat) (A F : N.Term n) → N.Term n
pack-program q A F = R.lam A (R.lam (R.app (R.shift F) (R.var fzero))
  (pack q (R.shift (R.shift A)) (R.shift (R.shift F)) (R.var (fsuc fzero)) (R.var fzero)))
pack-program-type : (q : Nat) (A F : N.Term n) → N.Term n
pack-program-type q A F = R.pi A (R.pi (R.app (R.shift F) (R.var fzero))
  (type q (R.shift (R.shift A)) (R.shift (R.shift F))))
pack-program-typed : {Γ : N.Context n} {A F : N.Term n} (q : Nat)
  → N.Typ Γ A (R.U a) → N.Typ Γ F (R.pi A (R.U b))
  → N.Typ Γ (pack-program q A F) (pack-program-type q A F)
pack-program-typed q hA hF = N.abstraction hA
  (N.abstraction (N.application (Sub.weakening hF) (N.lookup-var fzero))
    (pack-typed q (Sub.weakening (Sub.weakening hA)) (Sub.weakening (Sub.weakening hF))
      (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))

type-replace : (σ : Fin m → N.Term n) (q : Nat) (A F : N.Term m)
  → R.replace σ (type q A F) ≡ type q (R.replace σ A) (R.replace σ F)
type-replace σ q A F = cong (R.pi (R.U q))
  (L.arrow-replace (R.liftSubstitution σ) (continuation (R.shift A) (R.shift F) (R.var fzero)) (R.var fzero)
    ∙ cong (λ K → L.arrow K (R.var fzero))
      (continuation-replace (R.liftSubstitution σ) (R.shift A) (R.shift F) (R.var fzero)
        ∙ cong₂ (λ B G → continuation B G (R.var fzero)) (Algebra.replace-shift σ A) (Algebra.replace-shift σ F)))
pack-replace : (σ : Fin m → N.Term n) (q : Nat) (A F x y : N.Term m)
  → R.replace σ (pack q A F x y)
    ≡ pack q (R.replace σ A) (R.replace σ F) (R.replace σ x) (R.replace σ y)
pack-replace σ q A F x y = cong (R.lam (R.U q))
  (cong₂ R.lam
    (continuation-replace (R.liftSubstitution σ) (R.shift A) (R.shift F) (R.var fzero)
      ∙ cong₂ (λ B G → continuation B G (R.var fzero)) (Algebra.replace-shift σ A) (Algebra.replace-shift σ F))
    (cong₂ (λ u v → R.app (R.app (R.var fzero) u) v)
      (Algebra.replace-shift (R.liftSubstitution σ) (R.shift x) ∙ cong R.shift (Algebra.replace-shift σ x))
      (Algebra.replace-shift (R.liftSubstitution σ) (R.shift y) ∙ cong R.shift (Algebra.replace-shift σ y))))
