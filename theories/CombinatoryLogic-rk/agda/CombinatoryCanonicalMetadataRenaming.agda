{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalMetadataRenaming where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryPureRenaming as Pure
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalRenaming as Old
import CombinatoryCanonicalReadback as Read
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

Square : C.Context m → C.Context n → (Fin m → Fin n) → Set
Square Γ Δ ρ = ∀ i → Δ (ρ i) ≡ (fst (Γ i) , T.rename ρ (snd (Γ i)))

private
  rename-shift : (ρ : Fin m → Fin n) (D : T.Code m)
    → T.rename fsuc (T.rename ρ D) ≡ T.rename (Pure.lift ρ) (T.rename fsuc D)
  rename-shift ρ D = Pure.rename-compose ρ fsuc D ∙ sym (Pure.rename-compose fsuc (Pure.lift ρ) D)

lift-square : (Γ : C.Context m) (Δ : C.Context n) (ρ : Fin m → Fin n) → Square Γ Δ ρ
  → (a : Nat) (D : T.Code m)
  → Square (Atom.extend Γ a D) (Atom.extend Δ a (T.rename ρ D)) (Pure.lift ρ)
lift-square Γ Δ ρ square a D i = St.fin-cases
  (λ i → Atom.extend Δ a (T.rename ρ D) (Pure.lift ρ i)
    ≡ (fst (Atom.extend Γ a D i) , T.rename (Pure.lift ρ) (snd (Atom.extend Γ a D i)))) i
  (cong (λ D → a , D) (rename-shift ρ D))
  (λ j → cong (λ entry → fst entry , T.rename fsuc (snd entry)) (square j)
    ∙ cong (λ D → fst (Γ j) , D) (rename-shift ρ (snd (Γ j))))

mutual
  rename : (Γ : C.Context m) (Δ : C.Context n) (ρ : Fin m → Fin n) → Square Γ Δ ρ
    → {t : T.Code m} → Canon.Canonical Γ t → Canon.Canonical Δ (T.rename ρ t)
  rename Γ Δ ρ square (Canon.universe i) = Canon.universe i
  rename Γ Δ ρ square (Canon.neutral p) = Canon.neutral (rename-neutral Γ Δ ρ square p)
  rename Γ Δ ρ square (Canon.function a D body nD nb) = subst (Canon.Canonical Δ)
    (sym (Pure.compile A.classifier-program Γ Δ ρ square a D body))
    (Canon.function a (T.rename ρ D) (T.rename (Pure.lift ρ) body)
      (rename Γ Δ ρ square nD)
      (rename (Atom.extend Γ a D) (Atom.extend Δ a (T.rename ρ D)) (Pure.lift ρ)
        (lift-square Γ Δ ρ square a D) nb))
  rename Γ Δ ρ square (Canon.product a b D body nD nb) = subst (Canon.Canonical Δ)
    (sym (Pure.product Γ Δ ρ square a b D body))
    (Canon.product a b (T.rename ρ D) (T.rename (Pure.lift ρ) body)
      (rename Γ Δ ρ square nD)
      (rename (Atom.extend Γ a D) (Atom.extend Δ a (T.rename ρ D)) (Pure.lift ρ)
        (lift-square Γ Δ ρ square a D) nb))

  rename-neutral : (Γ : C.Context m) (Δ : C.Context n) (ρ : Fin m → Fin n) → Square Γ Δ ρ
    → {t : T.Code m} → Canon.Neutral Γ t → Canon.Neutral Δ (T.rename ρ t)
  rename-neutral Γ Δ ρ square (Canon.free i) = Canon.free (ρ i)
  rename-neutral Γ Δ ρ square (Canon.application a b D body {f} {x} nD nb nf nx) =
    subst (Canon.Neutral Δ)
      (cong (λ E → T.application a b (T.rename ρ D) E (T.rename ρ f) (T.rename ρ x))
        (sym (Pure.compile A.classifier-program Γ Δ ρ square a D body)))
      (Canon.application a b (T.rename ρ D) (T.rename (Pure.lift ρ) body)
        (rename Γ Δ ρ square nD)
        (rename (Atom.extend Γ a D) (Atom.extend Δ a (T.rename ρ D)) (Pure.lift ρ)
          (lift-square Γ Δ ρ square a D) nb)
        (rename-neutral Γ Δ ρ square nf) (rename Γ Δ ρ square nx))

weaken : (Γ : C.Context n) (a : Nat) (D : T.Code n) {t : T.Code n}
  → Canon.Canonical Γ t → Canon.Canonical (Atom.extend Γ a D) (T.rename fsuc t)
weaken Γ a D = rename Γ (Atom.extend Γ a D) fsuc (λ _ → refl)

weaken-readback : (Γ : C.Context n) (a : Nat) (D : T.Code n) {t : T.Code n}
  (nt : Canon.Canonical Γ t)
  → Read.read (Canon.normal (weaken Γ a D nt)) ≡ Raw.shift (Read.read (Canon.normal nt))
weaken-readback Γ a D nt = N.readback-independent (Canon.normal (weaken Γ a D nt)) (Old.weaken (Canon.normal nt))
  ∙ Read.weakening (Canon.normal nt)

open import Cubical.Foundations.Prelude using (subst-filler)
import DependentStrongImages as S

private
  transported-read : {Δ : C.Context n} {t u : T.Code n}
    (p : t ≡ u) (nt : Canon.Canonical Δ t)
    → Read.read (Canon.normal (subst (Canon.Canonical Δ) p nt)) ≡ Read.read (Canon.normal nt)
  transported-read {Δ = Δ} p nt = sym (λ i → Read.read (Canon.normal (subst-filler (Canon.Canonical Δ) p nt i)))

  transported-neutral : {Δ : C.Context n} {t u : T.Code n}
    (p : t ≡ u) (nt : Canon.Neutral Δ t)
    → Read.read (Canon.normal (Canon.neutral (subst (Canon.Neutral Δ) p nt))) ≡ Read.read (Canon.normal (Canon.neutral nt))
  transported-neutral {Δ = Δ} p nt = sym
    (λ i → Read.read (Canon.normal (Canon.neutral (subst-filler (Canon.Neutral Δ) p nt i))))

  lift-agrees : (ρ : Fin m → Fin n) → Pure.lift ρ ≡ Raw.liftRenaming ρ
  lift-agrees ρ = funExt (λ i → St.fin-cases (λ i → Pure.lift ρ i ≡ Raw.liftRenaming ρ i) i refl (λ _ → refl))

mutual
  readback-renaming : (Γ : C.Context m) (Δ : C.Context n) (ρ : Fin m → Fin n) (square : Square Γ Δ ρ)
    {t : T.Code m} (nt : Canon.Canonical Γ t)
    → Read.read (Canon.normal (rename Γ Δ ρ square nt)) ≡ Raw.rename ρ (Read.read (Canon.normal nt))
  readback-renaming Γ Δ ρ square (Canon.universe i) = refl
  readback-renaming Γ Δ ρ square (Canon.neutral p) = neutral-readback-renaming Γ Δ ρ square p
  readback-renaming Γ Δ ρ square (Canon.function a D body nD nb) =
    transported-read (sym (Pure.compile A.classifier-program Γ Δ ρ square a D body))
      (Canon.function a (T.rename ρ D) (T.rename (Pure.lift ρ) body)
        (rename Γ Δ ρ square nD)
        (rename (Atom.extend Γ a D) (Atom.extend Δ a (T.rename ρ D)) (Pure.lift ρ) (lift-square Γ Δ ρ square a D) nb))
    ∙ cong₂ Raw.lam (readback-renaming Γ Δ ρ square nD)
      (readback-renaming (Atom.extend Γ a D) (Atom.extend Δ a (T.rename ρ D)) (Pure.lift ρ)
        (lift-square Γ Δ ρ square a D) nb
        ∙ cong (λ ρ → Raw.rename ρ (Read.read (Canon.normal nb))) (lift-agrees ρ))
  readback-renaming Γ Δ ρ square (Canon.product a b D body nD nb) =
    transported-read (sym (Pure.product Γ Δ ρ square a b D body))
      (Canon.product a b (T.rename ρ D) (T.rename (Pure.lift ρ) body)
        (rename Γ Δ ρ square nD)
        (rename (Atom.extend Γ a D) (Atom.extend Δ a (T.rename ρ D)) (Pure.lift ρ) (lift-square Γ Δ ρ square a D) nb))
    ∙ cong₂ Raw.pi (readback-renaming Γ Δ ρ square nD)
      (readback-renaming (Atom.extend Γ a D) (Atom.extend Δ a (T.rename ρ D)) (Pure.lift ρ)
        (lift-square Γ Δ ρ square a D) nb
        ∙ cong (λ ρ → Raw.rename ρ (Read.read (Canon.normal nb))) (lift-agrees ρ))

  neutral-readback-renaming : (Γ : C.Context m) (Δ : C.Context n) (ρ : Fin m → Fin n) (square : Square Γ Δ ρ)
    {t : T.Code m} (nt : Canon.Neutral Γ t)
    → Read.read (Canon.normal (Canon.neutral (rename-neutral Γ Δ ρ square nt)))
      ≡ Raw.rename ρ (Read.read (Canon.normal (Canon.neutral nt)))
  neutral-readback-renaming Γ Δ ρ square (Canon.free i) = refl
  neutral-readback-renaming Γ Δ ρ square (Canon.application a b D body {f} {x} nD nb nf nx) =
    transported-neutral
      (cong (λ E → T.application a b (T.rename ρ D) E (T.rename ρ f) (T.rename ρ x))
        (sym (Pure.compile A.classifier-program Γ Δ ρ square a D body)))
      (Canon.application a b (T.rename ρ D) (T.rename (Pure.lift ρ) body)
        (rename Γ Δ ρ square nD)
        (rename (Atom.extend Γ a D) (Atom.extend Δ a (T.rename ρ D)) (Pure.lift ρ) (lift-square Γ Δ ρ square a D) nb)
        (rename-neutral Γ Δ ρ square nf) (rename Γ Δ ρ square nx))
    ∙ cong₂ Raw.app (neutral-readback-renaming Γ Δ ρ square nf) (readback-renaming Γ Δ ρ square nx)
