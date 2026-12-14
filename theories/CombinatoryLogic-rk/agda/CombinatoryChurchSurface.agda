{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchSurface where

-- Proof-free input elaboration. The input stores only Church binder type
-- annotations, variables and applications. Apparent simple types are inferred
-- structurally; arbitrary ill-typed inputs also have deterministic output.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BinderFreeCore using (Ty; ι; _⇒_)
import SKSource as L
import SKSourceEquality as Surface
import CombinatoryChurchEncoding as C
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryCanonicalAtoms as Atoms
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

domain codomain : Ty → Ty
domain ι = ι
domain (D ⇒ E) = D
codomain ι = ι
codomain (D ⇒ E) = E

include : Fin n → Fin (suc n)
include fzero = fzero
include (fsuc i) = fsuc (include i)

applied : (Γ : L.Con) → Ty → T.Code (suc (L.length Γ))
  → T.Code (suc (L.length Γ)) → T.Code (suc (L.length Γ))
applied Γ F f x = T.application (C.order (domain F)) (C.order (codomain F))
  (C.simple (domain F) (C.ground-index Γ))
  (C.family (domain F) (codomain F) (C.ground-index Γ)) f x

encode : (Γ : L.Con) → Surface.View (L.length Γ) → T.Code (suc (L.length Γ))
encode Γ (Surface.slot i) = T.var (include i)
encode Γ (Surface.literal i) = T.universe i
encode Γ (Surface.lambda D b) = Bracket.compile-fixed
  (C.declarations Γ) (C.order D) (C.simple D (C.ground-index Γ)) (encode (Γ L.▻ D) b)
encode Γ (Surface.apply f x) = applied Γ (Surface.apparent Γ f) (encode Γ f) (encode Γ x)

close : Surface.View zero → T.Code zero
close t = Bracket.compile-fixed Atoms.empty zero (T.universe zero) (encode L.ε t)

include-slot : ∀ {Γ D} (i : L.Var Γ D) → include (L.eraseVar i) ≡ C.slot i
include-slot L.vz = refl
include-slot (L.vs i) = cong fsuc (include-slot i)

agrees : ∀ {Γ D} (t : L.Source Γ D) → encode Γ (Surface.forget t) ≡ C.encode t
agrees (L.var i) = cong T.var (include-slot i)
agrees (L.ground i) = refl
agrees {Γ} (L.lam {A = D} b) = cong
  (Bracket.compile-fixed (C.declarations Γ) (C.order D) (C.simple D (C.ground-index Γ))) (agrees b)
agrees {Γ} (L.app {A = D} {D = E} f x) =
  cong (λ F → applied Γ F (encode Γ (Surface.forget f)) (encode Γ (Surface.forget x)))
    (Surface.check-type Γ (Surface.forget f) (D ⇒ E) (Surface.forget-check f))
  ∙ cong₂ (applied Γ (D ⇒ E)) (agrees f) (agrees x)

close-agrees : ∀ {D} (t : L.Source L.ε D) → close (Surface.forget t) ≡ C.close t
close-agrees t = cong (Bracket.compile-fixed Atoms.empty zero (T.universe zero)) (agrees t)
