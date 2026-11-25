{-# OPTIONS --cubical --safe --guardedness #-}
module NativeCombinators where

-- Native realizations of the dependent S/K/P atom families. These are
-- annotated original PTS terms, not extra constructors or a new checker.
open import PTSPrelude
open import FiniteSyntax hiding (_·_)
open import BoundedReduction
open import NativeTyping
open import NativeAlgebra
import NormalizedFamilies as NF
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.PropositionalTruncation using (∣_∣₁)

private
  variable
    n : Nat
  v0 : Term (suc n)
  v0 = var fzero
  v1 : Term (suc (suc n))
  v1 = var (fsuc fzero)
  v2 : Term (suc (suc (suc n)))
  v2 = var (fsuc (fsuc fzero))
  v3 : Term (suc (suc (suc (suc n))))
  v3 = var (fsuc (fsuc (fsuc fzero)))
  v4 : Term (suc (suc (suc (suc (suc n)))))
  v4 = var (fsuc (fsuc (fsuc (fsuc fzero))))
  v5 : Term (suc (suc (suc (suc (suc (suc n))))))
  v5 = var (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))

infixl 30 _·_
_·_ : Term n → Term n → Term n
_·_ = app

-- BEGINNATIVECOMBINATORS
K : (a b : Nat) → Term n
K a b = lam (U a) (lam (U b) (lam v1 (lam v1 v1)))

KType : (a b : Nat) → Term n
KType a b = pi (U a) (pi (U b) (pi v1 (pi v1 v3)))

P : (a b : Nat) → Term n
P a b = lam (U a) (lam (pi v0 (U b)) (pi v1 (v1 · v0)))

PType : (a b : Nat) → Term n
PType a b = pi (U a) (pi (pi v0 (U b)) (U (max (suc a) b)))

S : (a b c : Nat) → Term n
S a b c = lam (U a)
  (lam (pi v0 (U b))
    (lam (pi v1 (pi (v1 · v0) (U c)))
      (lam (pi v2 (pi (v2 · v0) (v2 · v1 · v0)))
        (lam (pi v3 (v3 · v0))
          (lam v4 (v2 · v0 · (v1 · v0)))))))

SType : (a b c : Nat) → Term n
SType a b c = pi (U a)
  (pi (pi v0 (U b))
    (pi (pi v1 (pi (v1 · v0) (U c)))
      (pi (pi v2 (pi (v2 · v0) (v2 · v1 · v0)))
        (pi (pi v3 (v3 · v0))
          (pi v4 (v3 · v0 · (v1 · v0)))))))
-- ENDNATIVECOMBINATORS

-- These expressions retain the exact rank arithmetic of Combinatory.agda.
kRank : Nat → Nat → Nat
kRank a b = max 1 (max 1 (max (suc a) (max (suc b) a)))

tailRank : Nat → Nat → Nat → Nat
tailRank a b c = max (suc (max (suc a) (max (suc b) c)))
  (max (suc (max (suc a) b)) (max (suc a) c))

sRank : Nat → Nat → Nat → Nat
sRank a b c = max 1 (max (suc (suc a))
  (max (suc (max (suc a) (suc b))) (tailRank a b c)))

K-typed : (Γ : Context n) (a b : Nat) → Typ Γ (K a b) (KType a b)
K-typed Γ a b = abstraction (universe a) (abstraction (universe b)
  (abstraction (lookup-var (fsuc fzero))
    (abstraction (lookup-var (fsuc fzero)) (lookup-var (fsuc fzero)))))

K-sorted : (Γ : Context n) (a b : Nat)
  → Typ Γ (KType a b) (U (kRank a b))
K-sorted Γ a b = product (universe a) (product (universe b)
  (product (lookup-var (fsuc fzero))
    (product (lookup-var (fsuc fzero)) (lookup-var (fsuc (fsuc (fsuc fzero)))))))

P-typed : (Γ : Context n) (a b : Nat) → Typ Γ (P a b) (PType a b)
P-typed Γ a b = abstraction (universe a)
  (abstraction (product (lookup-var fzero) (universe b))
    (product (lookup-var (fsuc fzero))
      (application (lookup-var (fsuc fzero)) (lookup-var fzero))))

P-sorted : (Γ : Context n) (a b : Nat)
  → Typ Γ (PType a b) (U (suc (suc a)))
P-sorted Γ a b = product (universe a)
  (product (product (lookup-var fzero) (universe b)) (universe (max (suc a) b)))

S-typed : (Γ : Context n) (a b c : Nat) → Typ Γ (S a b c) (SType a b c)
S-typed Γ a b c = abstraction (universe a)
  (abstraction (product (lookup-var fzero) (universe b))
    (abstraction (product (lookup-var (fsuc fzero))
      (product (application (lookup-var (fsuc fzero)) (lookup-var fzero)) (universe c)))
      (abstraction (product (lookup-var (fsuc (fsuc fzero)))
        (product (application (lookup-var (fsuc (fsuc fzero))) (lookup-var fzero))
          (application (application (lookup-var (fsuc (fsuc fzero)))
            (lookup-var (fsuc fzero))) (lookup-var fzero))))
        (abstraction (product (lookup-var (fsuc (fsuc (fsuc fzero))))
          (application (lookup-var (fsuc (fsuc (fsuc fzero)))) (lookup-var fzero)))
          (abstraction (lookup-var (fsuc (fsuc (fsuc (fsuc fzero)))))
            (application (application (lookup-var (fsuc (fsuc fzero))) (lookup-var fzero))
              (application (lookup-var (fsuc fzero)) (lookup-var fzero))))))))

S-sorted : (Γ : Context n) (a b c : Nat)
  → Typ Γ (SType a b c) (U (sRank a b c))
S-sorted Γ a b c = product (universe a)
  (product (product (lookup-var fzero) (universe b))
    (product (product (lookup-var (fsuc fzero))
      (product (application (lookup-var (fsuc fzero)) (lookup-var fzero)) (universe c)))
      (product (product (lookup-var (fsuc (fsuc fzero)))
        (product (application (lookup-var (fsuc (fsuc fzero))) (lookup-var fzero))
          (application (application (lookup-var (fsuc (fsuc fzero)))
            (lookup-var (fsuc fzero))) (lookup-var fzero))))
        (product (product (lookup-var (fsuc (fsuc (fsuc fzero))))
          (application (lookup-var (fsuc (fsuc (fsuc fzero)))) (lookup-var fzero)))
          (product (lookup-var (fsuc (fsuc (fsuc (fsuc fzero)))))
            (application (application (lookup-var (fsuc (fsuc (fsuc fzero))))
              (lookup-var fzero)) (application (lookup-var (fsuc fzero)) (lookup-var fzero))))))))

-- Forward native reduction of the fixed saturated heads, with arbitrary
-- arguments. No typing, normality, equality reflection or eta is assumed.
private
  finish : ∀ {t u v : Term n} → u ≡ v → Steps t u → Steps t v
  finish e p = subst (Steps _) e p

K-beta : (a b : Nat) (A B x y : Term n)
  → Steps (K a b · A · B · x · y) x
K-beta a b A B x y = finish (substitute-shift x y)
  (next (app-left (app-left (app-left beta)))
    (next (app-left (app-left beta))
      (next (app-left beta) (next beta done))))

P-beta : (a b : Nat) (A B : Term n)
  → Steps (P a b · A · B) (pi A (shift B · v0))
P-beta a b A B = finish
  (cong (λ T → pi T (shift B · v0)) (substitute-shift A B))
  (next (app-left beta) (next beta done))

S-beta : (a b c : Nat) (A B C f g x : Term n)
  → Steps (S a b c · A · B · C · f · g · x) (f · x · (g · x))
S-beta a b c A B C f g x = finish
  (cong₂ app
    (cong (λ h → h · x)
      (cong (λ h → substitute h x)
        (replace-shift (single g) (shift f) ∙ cong shift (substitute-shift f g))
        ∙ substitute-shift f x))
    (cong (λ h → h · x) (substitute-shift g x)))
  (next (app-left (app-left (app-left (app-left (app-left beta)))))
    (next (app-left (app-left (app-left (app-left beta))))
      (next (app-left (app-left (app-left beta)))
        (next (app-left (app-left beta))
          (next (app-left beta) (next beta done))))))

K-normal : (a b : Nat) → Normal (K {n} a b)
K-normal a b = tt , tt , tt , tt , tt

P-normal : (a b : Nat) → Normal (P {n} a b)
P-normal a b = tt , (tt , tt) , tt , tt , tt , tt

S-normal : (a b c : Nat) → Normal (S {n} a b c)
S-normal a b c = tt , (tt , tt) ,
  (tt , (tt , tt , tt) , tt) ,
  (tt , (tt , tt , tt) , (tt , tt , tt) , tt , tt) ,
  (tt , tt , tt , tt) , tt , (tt , tt , tt) , (tt , tt , tt) , tt

KType-normal : (a b : Nat) → Normal (KType {n} a b)
KType-normal a b = tt , tt , tt , tt , tt

PType-normal : (a b : Nat) → Normal (PType {n} a b)
PType-normal a b = tt , (tt , tt) , tt

SType-normal : (a b c : Nat) → Normal (SType {n} a b c)
SType-normal a b c = tt , (tt , tt) ,
  (tt , (tt , tt , tt) , tt) ,
  (tt , (tt , tt , tt) , (tt , tt , tt) , tt , tt) ,
  (tt , tt , tt , tt) , tt , (tt , tt , tt) , (tt , tt , tt) , tt

-- Typed-normal atoms and types enter the dependent normal algebra without
-- running normalization. Their stored syntax is the displayed realization.
K-typeNF : (Γ : Context n) (a b : Nat) → NF.TyNF Γ (kRank a b)
K-typeNF {n = n} Γ a b = NF.normal-at (KType a b) (KType-normal {n} a b) ∣ K-sorted Γ a b ∣₁

P-typeNF : (Γ : Context n) (a b : Nat) → NF.TyNF Γ (suc (suc a))
P-typeNF {n = n} Γ a b = NF.normal-at (PType a b) (PType-normal {n} a b) ∣ P-sorted Γ a b ∣₁

S-typeNF : (Γ : Context n) (a b c : Nat) → NF.TyNF Γ (sRank a b c)
S-typeNF {n = n} Γ a b c = NF.normal-at (SType a b c) (SType-normal {n} a b c) ∣ S-sorted Γ a b c ∣₁

K-NF : (Γ : Context n) (a b : Nat) → NF.NfAt Γ (KType a b)
K-NF {n = n} Γ a b = NF.normal-at (K a b) (K-normal {n} a b) ∣ K-typed Γ a b ∣₁

P-NF : (Γ : Context n) (a b : Nat) → NF.NfAt Γ (PType a b)
P-NF {n = n} Γ a b = NF.normal-at (P a b) (P-normal {n} a b) ∣ P-typed Γ a b ∣₁

S-NF : (Γ : Context n) (a b c : Nat) → NF.NfAt Γ (SType a b c)
S-NF {n = n} Γ a b c = NF.normal-at (S a b c) (S-normal {n} a b c) ∣ S-typed Γ a b c ∣₁

-- Raw realizations of all seven application guards in Combinatory.Template.
-- Each endpoint is an exact native product type, not merely convertible to
-- one. Interpreting the QIIRT's mutual constructors is a separate obligation.
module STelescope (Γ : Context n) (a b c : Nat) where
  ΓA = extend Γ (U a)
  BCode : Term (suc n)
  BCode = pi v0 (U b)
  ΓAB = extend ΓA BCode
  CCode : Term (suc (suc n))
  CCode = pi v1 (pi (v1 · v0) (U c))
  ΓABC = extend ΓAB CCode
  F : Term (suc (suc (suc n)))
  F = pi v2 (pi (v2 · v0) (v2 · v1 · v0))
  ΓABCf = extend ΓABC F
  G : Term (suc (suc (suc (suc n))))
  G = pi v3 (v3 · v0)
  ΓABCfg = extend ΓABCf G
  ΓABCfgx = extend ΓABCfg v4
  ΓABx = extend ΓAB v1
  ΓABCx = extend ΓABC v2
  ΓABCxy = extend ΓABCx (v2 · v0)

  BCode-sorted : Typ ΓA BCode (U (suc a))
  BCode-sorted = product (lookup-var fzero) (universe b)

  CCode-sorted : Typ ΓAB CCode (U (max (suc a) (suc b)))
  CCode-sorted = product (lookup-var (fsuc fzero))
    (product (application (lookup-var (fsuc fzero)) (lookup-var fzero)) (universe c))

  F-sorted : Typ ΓABC F (U (max (suc a) (max (suc b) c)))
  F-sorted = product (lookup-var (fsuc (fsuc fzero)))
    (product (application (lookup-var (fsuc (fsuc fzero))) (lookup-var fzero))
      (application (application (lookup-var (fsuc (fsuc fzero)))
        (lookup-var (fsuc fzero))) (lookup-var fzero)))

  G-sorted : Typ ΓABCf G (U (max (suc a) b))
  G-sorted = product (lookup-var (fsuc (fsuc (fsuc fzero))))
    (application (lookup-var (fsuc (fsuc (fsuc fzero)))) (lookup-var fzero))

  wf-ABC : WellFormed Γ → WellFormed ΓABC
  wf-ABC wf = wf-extend (wf-extend (wf-extend wf (universe a)) BCode-sorted) CCode-sorted

  wf-ABx : WellFormed Γ → WellFormed ΓABx
  wf-ABx wf = wf-extend (wf-extend (wf-extend wf (universe a)) BCode-sorted)
    (lookup-var (fsuc fzero))

  wf-ABCx : WellFormed Γ → WellFormed ΓABCx
  wf-ABCx wf = wf-extend (wf-ABC wf) (lookup-var (fsuc (fsuc fzero)))

  wf-ABCxy : WellFormed Γ → WellFormed ΓABCxy
  wf-ABCxy wf = wf-extend (wf-ABCx wf)
    (application (lookup-var (fsuc (fsuc fzero))) (lookup-var fzero))

  wf-ABCfgx : WellFormed Γ → WellFormed ΓABCfgx
  wf-ABCfgx wf = wf-extend (wf-extend (wf-extend (wf-ABC wf) F-sorted) G-sorted)
    (lookup-var (fsuc (fsuc (fsuc (fsuc fzero)))))

  B-guard : Typ ΓABx v1 (pi v2 (U b))
  B-guard = lookup-var (fsuc fzero)

  C-guard : Typ ΓABCx v1 (pi v3 (pi (v3 · v0) (U c)))
  C-guard = lookup-var (fsuc fzero)

  Cx-guard : Typ ΓABCx (v1 · v0) (pi (v2 · v0) (U c))
  Cx-guard = application C-guard (lookup-var fzero)

  CxWeak-guard : Typ ΓABCxy (v2 · v1) (pi (v3 · v1) (U c))
  CxWeak-guard = application (lookup-var (fsuc (fsuc fzero))) (lookup-var (fsuc fzero))

  G-guard : Typ ΓABCfgx v1 (pi v5 (v5 · v0))
  G-guard = lookup-var (fsuc fzero)

  DiagC-guard : Typ ΓABCfgx v3 (pi v5 (pi (v5 · v0) (U c)))
  DiagC-guard = lookup-var (fsuc (fsuc (fsuc fzero)))

  DiagCx-guard : Typ ΓABCfgx (v3 · v0) (pi (v4 · v0) (U c))
  DiagCx-guard = application DiagC-guard (lookup-var fzero)

K-replace : ∀ {m} (σ : Fin m → Term n) (a b : Nat)
  → replace σ (K a b) ≡ K a b
K-replace σ a b = refl

P-replace : ∀ {m} (σ : Fin m → Term n) (a b : Nat)
  → replace σ (P a b) ≡ P a b
P-replace σ a b = refl

S-replace : ∀ {m} (σ : Fin m → Term n) (a b c : Nat)
  → replace σ (S a b c) ≡ S a b c
S-replace σ a b c = refl

KType-replace : ∀ {m} (σ : Fin m → Term n) (a b : Nat)
  → replace σ (KType a b) ≡ KType a b
KType-replace σ a b = refl

PType-replace : ∀ {m} (σ : Fin m → Term n) (a b : Nat)
  → replace σ (PType a b) ≡ PType a b
PType-replace σ a b = refl

SType-replace : ∀ {m} (σ : Fin m → Term n) (a b c : Nat)
  → replace σ (SType a b c) ≡ SType a b c
SType-replace σ a b c = refl
