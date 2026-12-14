{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalWeakening where

-- Keep the chosen weakened domain certificate when opening a declaration.
-- This gives small native context indices for literal variables/universes;
-- all executable codes are still ordinary source renamings.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Unit using (tt)
import CombinatoryAnnotatedCode as Code
import CombinatoryCanonicalMetadata as Canon
private module T = Code.Syntax Code.CatalogueAtom
import CatalogueStages as St
import CombinatoryAnnotatedBracket as C
import CombinatoryPureRenaming as Pure
import CombinatoryCanonicalMetadataRenaming as Square
import CombinatoryNormalAlgebra as N
import CombinatoryNormalRenaming as R
import NativeTyping as Native
import NativeSubstitution as Sub
import NativeInversion as Inversion
import BoundedReduction as Raw
private variable n a b d : Nat

under : {Γ : Native.Context n} {Δ : C.Context n} (D : N.Type Γ Δ d) (A : N.Type Γ Δ a)
  → R.Renaming (N.native-extension A) (N.code-extension A)
      (N.native-extension (N.weaken-type D A)) (N.code-extension (N.weaken-type D A))
under {a = a} {Γ = Γ} {Δ = Δ} D A = R.context-map (Pure.lift fsuc)
  (Square.lift-square Δ (N.code-extension D) fsuc (λ _ → refl) a (N.Type.code A))
  (subst (λ V → Sub.TypedRen (N.native-extension A) (Native.extend (N.native-extension D) V) (Pure.lift fsuc))
    (sym (N.weaken-type-read D A))
    (subst (Sub.TypedRen (N.native-extension A) (Native.extend (N.native-extension D) (Raw.shift (N.read-type A))))
      (sym lift-agrees) (Sub.typed-ren-lift {Γ = Γ} {Δ = N.native-extension D} Sub.typed-ren-shift (N.read-type A))))
  where
  lift-agrees : Pure.lift fsuc ≡ Raw.liftRenaming {m = n} fsuc
  lift-agrees = funExt (λ i → St.fin-cases (λ i → Pure.lift fsuc i ≡ Raw.liftRenaming fsuc i) i refl (λ _ → refl))

module Fresh {n a b : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (A : N.Type Γ Δ a) (B : N.Type (N.native-extension A) (N.code-extension A) b) where
  type = N.product A B
  domain = N.weaken-type type A
  lifted = under type A
  family = R.Along.type lifted B
  private
    lift-agrees : Pure.lift fsuc ≡ Raw.liftRenaming {m = n} fsuc
    lift-agrees = funExt (λ i → St.fin-cases (λ i → Pure.lift fsuc i ≡ Raw.liftRenaming fsuc i) i refl (λ _ → refl))
    path = N.weaken-type-read type type ∙ cong₂ Raw.pi (sym (N.weaken-type-read type A))
      (sym (R.Along.read-type lifted B ∙ cong (λ τ → Raw.rename τ (N.read-type B)) lift-agrees))
  classifier = N.product domain family
  abstract
    typed : Native.Typ (N.native-extension type) (Raw.var fzero) (N.read-type classifier)
    typed = N.TermEvidence.typed (N.Term.evidence
      (N.convert {A = N.weaken-type type type} (N.product domain family) (Inversion.beta-path path) (N.newest type)))
  term : N.Term classifier
  term = N.normal-term (T.var fzero) (N.term-evidence (Canon.neutral (Canon.free fzero)) tt typed)
