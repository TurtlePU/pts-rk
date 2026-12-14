{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTupleAppend where

-- Append one genuinely typed argument to a tuple and its actual application
-- sequence. The substitution is constructed recursively, with no cast or
-- requested application equation supplied by the caller.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Foundations.Prelude using (J)
open import Cubical.Data.Unit.Base using (tt)
import StrongCombinatory as C
import CatalogueStages as St
open import CombinatoryTransport using (retargetAp; runAp-cong)
open import CombinatoryCatalogueNaturality using (retargetTuple)
open C.Catalogue using (Telescope; done; step; end; base-sub; TupleSpine; runTuple)

private variable Γ Δ : C.Con

snoc-ranks : ∀ {n} → St.Ranks n → Nat → St.Ranks (suc n)
snoc-ranks St.[] a = a St.∷ St.[]
snoc-ranks (b St.∷ rs) a = b St.∷ snoc-ranks rs a

appendTel : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  → C.Ty (end T) a → Telescope Δ (snoc-ranks rs a)
appendTel done A = step A done
appendTel (step D T) A = step D (appendTel T A)

extend-sub : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) (σ : C.Sub Γ (end T)) (x : C.Tm Γ)
  → C.tyOf x ≡ (a , C.subTy A σ) → C.Sub Γ (end (appendTel T A))
extend-sub done A σ x px = C.pair σ x px
extend-sub (step D T) A σ x px = extend-sub T A σ x px

extend-base : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) (σ : C.Sub Γ (end T)) (x : C.Tm Γ)
  (px : C.tyOf x ≡ (a , C.subTy A σ))
  → base-sub (appendTel T A) (extend-sub T A σ x px) ≡ base-sub T σ
extend-base done A σ x px = C.beta-fst σ x px
extend-base (step D T) A σ x px = cong C.fstS (extend-base T A σ x px)

appendTuple : ∀ {n a} {rs : St.Ranks n} (T : Telescope Δ rs)
  (A : C.Ty (end T) a) (σ : C.Sub Γ (end T)) (h x : C.Tm Γ)
  (px : C.tyOf x ≡ (a , C.subTy A σ)) (ds : TupleSpine T σ h)
  (d : C.Ap (runTuple T σ h ds) x)
  → Σ (TupleSpine (appendTel T A) (extend-sub T A σ x px) h)
      (λ more → runTuple (appendTel T A) (extend-sub T A σ x px) h more ≡ C.runAp d)
appendTuple done A σ h x px ds d = (d′ , tt) , sym p
  where
  xp : x ≡ C.sndS (C.pair σ x px)
  xp = sym (C.beta-snd-derived σ x px)
  d′ : C.Ap h (C.sndS (C.pair σ x px))
  d′ = retargetAp d refl xp
  p : C.runAp d ≡ C.runAp d′
  p = runAp-cong d d′ refl xp refl
appendTuple (step D T) A σ h x px (d₀ , ds) d =
  (d₀′ , fst aligned) , sym (snd aligned) ∙ snd more
  where
  σ′ = extend-sub T A σ x px
  xp : C.sndS (base-sub T σ) ≡ C.sndS (base-sub (appendTel T A) σ′)
  xp = cong C.sndS (sym (extend-base T A σ x px))
  d₀′ : C.Ap h (C.sndS (base-sub (appendTel T A) σ′))
  d₀′ = retargetAp d₀ refl xp
  p : C.runAp d₀ ≡ C.runAp d₀′
  p = runAp-cong d₀ d₀′ refl xp refl
  more = appendTuple T A σ (C.runAp d₀) x px ds d
  aligned = retargetTuple (appendTel T A) σ′ (fst more) p

Package : C.Con → Nat → Set
Package Γ n = Σ (St.Ranks n) (Telescope Γ)

pack : ∀ {n} {rs : St.Ranks n} → Telescope Γ rs → Package Γ n
pack {rs = rs} T = rs , T

bind-package : ∀ {n a} (A : C.Ty Γ a) → Package (C.ext Γ A) n → Package Γ (suc n)
bind-package {a = a} A (rs , T) = a St.∷ rs , step A T

prefix-zero-package : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs)
  → pack (C.Catalogue.prefix T fzero) ≡ (St.[] , done)
prefix-zero-package done = refl
prefix-zero-package (step A T) = refl

prefix-snoc-package : ∀ {n} {rs : St.Ranks n} (T : Telescope Γ rs) (j : Fin n)
  → pack (C.Catalogue.prefix T (fsuc j))
    ≡ pack (appendTel (C.Catalogue.domain-telescope T j) (C.Catalogue.domain-type T j))
prefix-snoc-package done ()
prefix-snoc-package (step A T) j = St.fin-cases
  (λ j → pack (C.Catalogue.prefix (step A T) (fsuc j))
    ≡ pack (appendTel (C.Catalogue.domain-telescope (step A T) j)
      (C.Catalogue.domain-type (step A T) j))) j
  (cong (bind-package A) (prefix-zero-package T))
  (λ q → cong (bind-package A) (prefix-snoc-package T q))

package-end : ∀ {n} → Package Δ n → C.Con
package-end P = end (snd P)

-- Transport the whole dependent tuple package together. The run equation
-- is proved by equality elimination, never by an assumed target equality.
moveTuple : ∀ {n} {P Q : Package Δ n} (p : P ≡ Q)
  (σ : C.Sub Γ (package-end P)) (h : C.Tm Γ) (ds : TupleSpine (snd P) σ h)
  → Σ (C.Sub Γ (package-end Q)) (λ σ′ → Σ (TupleSpine (snd Q) σ′ h)
      (λ ds′ → runTuple (snd P) σ h ds ≡ runTuple (snd Q) σ′ h ds′))
moveTuple {Γ = Γ} {P = P} p σ h ds = J
  (λ Q p → Σ (C.Sub Γ (package-end Q)) (λ σ′ → Σ (TupleSpine (snd Q) σ′ h)
    (λ ds′ → runTuple (snd P) σ h ds ≡ runTuple (snd Q) σ′ h ds′)))
  (σ , ds , refl) p
