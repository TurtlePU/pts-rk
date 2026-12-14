{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySourceComputationLaws where

-- Source equations for the actual canonical compiler and hereditary steps.
-- No native conversion or normalization premise occurs in these laws.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedBracketProofs as BP
import CombinatoryAnnotatedOpening as O
import CombinatoryAnnotatedOpeningProofs as OP
import CombinatoryCanonicalAtoms as Atom
import CombinatoryHereditary as H
import CombinatoryRawBracket as Raw
import CombinatoryPrefixReannotation as P
import CombinatoryPrefixReannotationErasure as PE
import CatalogueBasis as Basis
import CatalogueStages as Stage
import DependentBracketImages as I
import DependentNeutralSubstitution as NS
import DependentStrongEquality as Base
import CombinatorySourceEquality as Eq
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat
open I using (_·_)

path : {x y : I.Code n} → x ≡ y → Eq._≈_ x y
path {x = x} p = subst (Eq._≈_ x) p Eq.refl≈

erased : (Fin m → T.Code n) → Fin m → I.Code n
erased σ i = Raw.erase (σ i)

replace-code : (Fin m → T.Code n) → T.Code m → I.Code n
replace-code σ t = I.replace (erased σ) (Raw.erase t)

erase-lift : (σ : Fin m → T.Code n)
  → erased (H.lift σ) ≡ NS.lift (erased σ)
erase-lift σ = funExt λ i → Stage.fin-cases
  (λ i → Raw.erase (H.lift σ i) ≡ NS.lift (erased σ) i) i refl
  (λ j → BP.erase-rename fsuc (σ j))

function : (σ : Fin m → T.Code n) (Ψ : C.Context m) (Δ : C.Context n)
  (a : Nat) (D : T.Code m) (body : T.Code (suc m))
  (D′ : T.Code n) (body′ : T.Code (suc n))
  → Eq._≈_ (replace-code σ D) (Raw.erase D′)
  → Eq._≈_ (replace-code (H.lift σ) body) (Raw.erase body′)
  → Eq._≈_ (replace-code σ (C.compile-fixed Ψ a D body))
      (Raw.erase (C.compile-fixed Δ a D′ body′))
function σ Ψ Δ a D body D′ body′ eD eb = Eq.image
  (NS.image-replace (erased σ) (BP.compiles-to-image A.classifier-program Ψ a D body))
  (BP.compiles-to-image A.classifier-program Δ a D′ body′) eD
  (Eq.trans≈ (path (cong (λ τ → I.replace τ (Raw.erase body)) (sym (erase-lift σ)))) eb)

product : (σ : Fin m → T.Code n) (Ψ : C.Context m) (Δ : C.Context n)
  (a b : Nat) (D : T.Code m) (body : T.Code (suc m))
  (D′ : T.Code n) (body′ : T.Code (suc n))
  → Eq._≈_ (replace-code σ D) (Raw.erase D′)
  → Eq._≈_ (replace-code (H.lift σ) body) (Raw.erase body′)
  → Eq._≈_ (replace-code σ (Atom.product Ψ a b D body))
      (Raw.erase (Atom.product Δ a b D′ body′))
product σ Ψ Δ a b D body D′ body′ eD eb = Eq.trans≈
  (path (cong (I.replace (erased σ)) (PE.annotated-erase (P.original (Basis.P a b))
    (P.snoc (P.snoc P.empty D) (C.compile-fixed Ψ a D body)) (0 , refl))))
  (Eq.trans≈ (Eq.application (Eq.application Eq.refl≈ eD)
    (function σ Ψ Δ a D body D′ body′ eD eb))
    (path (sym (PE.annotated-erase (P.original (Basis.P a b))
      (P.snoc (P.snoc P.empty D′) (C.compile-fixed Δ a D′ body′)) (0 , refl)))))

beta : (Δ : C.Context n) (a : Nat) (D : T.Code n)
  (body : T.Code (suc n)) (x : T.Code n)
  → Eq._≈_ (Raw.erase (C.compile-fixed Δ a D body) · Raw.erase x)
      (replace-code (O.single x) body)
beta Δ a D body x = Eq.trans≈ (Eq.basic (Base.beta-image image (Raw.erase x)))
  (path (cong₂ I.replace (sym (funExt (OP.erase-single x))) (I.open-exact image)))
  where image = BP.compiles-to-image A.classifier-program Δ a D body
