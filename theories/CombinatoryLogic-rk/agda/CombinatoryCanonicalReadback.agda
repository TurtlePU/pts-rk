{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalReadback where

-- Readback is confined to the correctness proof. Fresh-variable code lifting
-- agrees with original native renaming, independently of transported source
-- invariants or the compiler declaration environment selected by the proof.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst-filler)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryPureRenaming as Pure
import CombinatoryCanonicalInputs as N
import CombinatoryCanonicalRenaming as R
import DependentStrongImages as S
import BoundedReduction as Raw
import NativeTyping as Native
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

read : {t : T.Code n} → N.Normal t → Native.Term n
read p = S.readback (N.strong p)

private
  transported : {t u : T.Code n} (p : t ≡ u) (nt : N.Normal t)
    → read (subst N.Normal p nt) ≡ read nt
  transported p nt = sym (λ i → read (subst-filler N.Normal p nt i))

  lift-agrees : (ρ : Fin m → Fin n) (i : Fin (suc m))
    → Pure.lift ρ i ≡ Raw.liftRenaming ρ i
  lift-agrees ρ i = St.fin-cases (λ i → Pure.lift ρ i ≡ Raw.liftRenaming ρ i) i refl (λ _ → refl)

mutual
  rename-readback : (e : R.Embedding m n) {t : T.Code m} (nt : N.Normal t)
    → read (R.normal e nt) ≡ Raw.rename (R.Embedding.forward e) (read nt)
  rename-readback e (N.universe i) = refl
  rename-readback e (N.neutral p) = neutral-readback e p
  rename-readback e (N.function Γ a D body nD nb) = transported
    (sym (Pure.compile A.classifier-program Γ (R.context e Γ) (R.Embedding.forward e) (R.context-square e Γ) a D body))
    (N.function (R.context e Γ) a (T.rename (R.Embedding.forward e) D)
      (T.rename (Pure.lift (R.Embedding.forward e)) body) (R.normal e nD) (R.normal (R.lift e) nb))
    ∙ cong₂ Raw.lam (rename-readback e nD)
      (rename-readback (R.lift e) nb ∙ cong (λ ρ → Raw.rename ρ (read nb)) (funExt (lift-agrees (R.Embedding.forward e))))
  rename-readback e (N.product Γ a b D body nD nb) = transported
    (sym (Pure.product Γ (R.context e Γ) (R.Embedding.forward e) (R.context-square e Γ) a b D body))
    (N.product (R.context e Γ) a b (T.rename (R.Embedding.forward e) D)
      (T.rename (Pure.lift (R.Embedding.forward e)) body) (R.normal e nD) (R.normal (R.lift e) nb))
    ∙ cong₂ Raw.pi (rename-readback e nD)
      (rename-readback (R.lift e) nb ∙ cong (λ ρ → Raw.rename ρ (read nb)) (funExt (lift-agrees (R.Embedding.forward e))))

  neutral-readback : (e : R.Embedding m n) {t : T.Code m} (nt : N.Neutral t)
    → S.read-neutral (N.neutral-strong (R.neutral e nt))
      ≡ Raw.rename (R.Embedding.forward e) (S.read-neutral (N.neutral-strong nt))
  neutral-readback e (N.free i) = refl
  neutral-readback e (N.application nf nx) = cong₂ Raw.app (neutral-readback e nf) (rename-readback e nx)

weakening : {t : T.Code n} (nt : N.Normal t) → read (R.weaken nt) ≡ Raw.shift (read nt)
weakening = rename-readback R.weakening
