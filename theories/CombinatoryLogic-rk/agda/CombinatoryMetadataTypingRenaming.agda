{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryMetadataTypingRenaming where

-- Metadata guards survive ordinary typed preserve. In particular, lifting
-- a canonical substitution beneath a fresh declaration does not import an
-- assumed typed normalizer or forget the original native guards.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2; subst-filler)
open import Cubical.Data.Unit using (tt)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryPureRenaming as Pure
import CombinatoryCanonicalMetadata as Canon
import CombinatoryCanonicalMetadataRenaming as R
open import CombinatoryMetadataTyping
import NativeTyping as Native
import NativeSubstitution as Sub
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

private
  transported : {Γ : Native.Context n} {Δ : C.Context n} {t u : T.Code n}
    (p : t ≡ u) (nt : Canon.Canonical Δ t) → Proper Γ nt → Proper Γ (subst (Canon.Canonical Δ) p nt)
  transported {Γ = Γ} {Δ} p nt h = transport
    (λ i → Proper Γ (subst-filler (Canon.Canonical Δ) p nt i)) h

  transported-neutral : {Γ : Native.Context n} {Δ : C.Context n} {t u : T.Code n}
    (p : t ≡ u) (nt : Canon.Neutral Δ t) → ProperNeutral Γ nt → ProperNeutral Γ (subst (Canon.Neutral Δ) p nt)
  transported-neutral {Γ = Γ} {Δ} p nt h = transport
    (λ i → ProperNeutral Γ (subst-filler (Canon.Neutral Δ) p nt i)) h

  lift-agrees : (ρ : Fin m → Fin n) → Pure.lift ρ ≡ Raw.liftRenaming ρ
  lift-agrees ρ = funExt (λ i → St.fin-cases (λ i → Pure.lift ρ i ≡ Raw.liftRenaming ρ i) i refl (λ _ → refl))

  lift-native : {Γ : Native.Context m} {Δ : Native.Context n} {ρ : Fin m → Fin n}
    → Sub.TypedRen Γ Δ ρ → (D : Native.Term m) (D′ : Native.Term n)
    → D′ ≡ Raw.rename ρ D
    → Sub.TypedRen (Native.extend Γ D) (Native.extend Δ D′) (Pure.lift ρ)
  lift-native {Γ = Γ} {Δ} {ρ} hρ D D′ eq = subst
    (λ D′ → Sub.TypedRen (Native.extend Γ D) (Native.extend Δ D′) (Pure.lift ρ)) (sym eq)
    (subst (Sub.TypedRen (Native.extend Γ D) (Native.extend Δ (Raw.rename ρ D))) (sym (lift-agrees ρ))
      (Sub.typed-ren-lift {Γ = Γ} {Δ = Δ} hρ D))

  sort-renaming : {Γ : Native.Context m} {Δ : Native.Context n}
    (Ψ : C.Context m) (Ω : C.Context n) (ρ : Fin m → Fin n) (square : R.Square Ψ Ω ρ)
    (hρ : Sub.TypedRen Γ Δ ρ) {t : T.Code m} (nt : Canon.Canonical Ψ t) {r : Nat}
    → Native.Typ Γ (read nt) (Raw.U r) → Native.Typ Δ (read (R.rename Ψ Ω ρ square nt)) (Raw.U r)
  sort-renaming {Δ = Δ} Ψ Ω ρ square hρ nt {r} ht = subst (λ t → Native.Typ Δ t (Raw.U r))
    (sym (R.readback-renaming Ψ Ω ρ square nt)) (Sub.typed-renaming hρ ht)

mutual
  preserve : {Γ : Native.Context m} {Δ : Native.Context n}
    (Ψ : C.Context m) (Ω : C.Context n) (ρ : Fin m → Fin n) (square : R.Square Ψ Ω ρ)
    → Sub.TypedRen Γ Δ ρ → {t : T.Code m} (nt : Canon.Canonical Ψ t)
    → Proper Γ nt → Proper Δ (R.rename Ψ Ω ρ square nt)
  preserve Ψ Ω ρ square hρ (Canon.universe i) ht = tt
  preserve Ψ Ω ρ square hρ (Canon.neutral p) ht = renaming-neutral Ψ Ω ρ square hρ p ht
  preserve {Γ = Γ} {Δ = Δ} Ψ Ω ρ square hρ (Canon.function a D body nD nb) (hD , pD , pb) =
    transported (sym (Pure.compile A.classifier-program Ψ Ω ρ square a D body)) constructed
      (sort-renaming Ψ Ω ρ square hρ nD hD , preserve Ψ Ω ρ square hρ nD pD ,
        preserve Ψ′ Ω′ (Pure.lift ρ) square′ hρ′ nb pb)
    where
    Ψ′ = Atom.extend Ψ a D
    Ω′ = Atom.extend Ω a (T.rename ρ D)
    square′ = R.lift-square Ψ Ω ρ square a D
    nD′ = R.rename Ψ Ω ρ square nD
    hρ′ = lift-native {Γ = Γ} {Δ = Δ} hρ (read nD) (read nD′) (R.readback-renaming Ψ Ω ρ square nD)
    constructed = Canon.function a (T.rename ρ D) (T.rename (Pure.lift ρ) body) nD′
      (R.rename Ψ′ Ω′ (Pure.lift ρ) square′ nb)
  preserve {Γ = Γ} {Δ = Δ} Ψ Ω ρ square hρ (Canon.product a b D body nD nb) (hD , hb , pD , pb) =
    transported (sym (Pure.product Ψ Ω ρ square a b D body)) constructed
      (sort-renaming Ψ Ω ρ square hρ nD hD , sort-renaming Ψ′ Ω′ (Pure.lift ρ) square′ hρ′ nb hb ,
        preserve Ψ Ω ρ square hρ nD pD , preserve Ψ′ Ω′ (Pure.lift ρ) square′ hρ′ nb pb)
    where
    Ψ′ = Atom.extend Ψ a D
    Ω′ = Atom.extend Ω a (T.rename ρ D)
    square′ = R.lift-square Ψ Ω ρ square a D
    nD′ = R.rename Ψ Ω ρ square nD
    hρ′ = lift-native {Γ = Γ} {Δ = Δ} hρ (read nD) (read nD′) (R.readback-renaming Ψ Ω ρ square nD)
    constructed = Canon.product a b (T.rename ρ D) (T.rename (Pure.lift ρ) body) nD′
      (R.rename Ψ′ Ω′ (Pure.lift ρ) square′ nb)

  renaming-neutral : {Γ : Native.Context m} {Δ : Native.Context n}
    (Ψ : C.Context m) (Ω : C.Context n) (ρ : Fin m → Fin n) (square : R.Square Ψ Ω ρ)
    → Sub.TypedRen Γ Δ ρ → {t : T.Code m} (nt : Canon.Neutral Ψ t)
    → ProperNeutral Γ nt → ProperNeutral Δ (R.rename-neutral Ψ Ω ρ square nt)
  renaming-neutral Ψ Ω ρ square hρ (Canon.free i) ht = tt
  renaming-neutral {Γ = Γ} {Δ = Δ} Ψ Ω ρ square hρ
    (Canon.application a b D body {f} {x} nD nb nf nx) (hD , hb , hf , hx , pD , pb , pf , px) =
    transported-neutral code-path constructed
      (sort-renaming Ψ Ω ρ square hρ nD hD , sort-renaming Ψ′ Ω′ (Pure.lift ρ) square′ hρ′ nb hb ,
        hf′ , hx′ , preserve Ψ Ω ρ square hρ nD pD , preserve Ψ′ Ω′ (Pure.lift ρ) square′ hρ′ nb pb ,
        renaming-neutral Ψ Ω ρ square hρ nf pf , preserve Ψ Ω ρ square hρ nx px)
    where
    Ψ′ = Atom.extend Ψ a D
    Ω′ = Atom.extend Ω a (T.rename ρ D)
    square′ = R.lift-square Ψ Ω ρ square a D
    nD′ = R.rename Ψ Ω ρ square nD
    nb′ = R.rename Ψ′ Ω′ (Pure.lift ρ) square′ nb
    nf′ = R.rename-neutral Ψ Ω ρ square nf
    nx′ = R.rename Ψ Ω ρ square nx
    dp = R.readback-renaming Ψ Ω ρ square nD
    bp = R.readback-renaming Ψ′ Ω′ (Pure.lift ρ) square′ nb ∙ cong (λ ρ → Raw.rename ρ (read nb)) (lift-agrees ρ)
    fp = R.neutral-readback-renaming Ψ Ω ρ square nf
    xp = R.readback-renaming Ψ Ω ρ square nx
    hρ′ = lift-native {Γ = Γ} {Δ = Δ} hρ (read nD) (read nD′) dp
    hf′ : Native.Typ Δ (read (Canon.neutral nf′)) (Raw.pi (read nD′) (read nb′))
    hf′ = subst2 (Native.Typ Δ) (sym fp) (sym (cong₂ Raw.pi dp bp)) (Sub.typed-renaming hρ hf)
    hx′ : Native.Typ Δ (read nx′) (read nD′)
    hx′ = subst2 (Native.Typ Δ) (sym xp) (sym dp) (Sub.typed-renaming hρ hx)
    constructed = Canon.application a b (T.rename ρ D) (T.rename (Pure.lift ρ) body) nD′ nb′ nf′ nx′
    code-path = cong (λ E → T.application a b (T.rename ρ D) E (T.rename ρ f) (T.rename ρ x))
      (sym (Pure.compile A.classifier-program Ψ Ω ρ square a D body))

weaken : {Γ : Native.Context n} (Ψ : C.Context n) (a : Nat) (D : T.Code n) (V : Native.Term n)
  {t : T.Code n} (nt : Canon.Canonical Ψ t)
  → Proper Γ nt → Proper (Native.extend Γ V) (R.weaken Ψ a D nt)
weaken Ψ a D V nt = preserve Ψ (Atom.extend Ψ a D) fsuc (λ _ → refl) Sub.typed-ren-shift nt
