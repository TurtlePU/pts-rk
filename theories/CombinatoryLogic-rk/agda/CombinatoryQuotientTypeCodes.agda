{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryQuotientTypeCodes where

-- Every source type has one actual source universe code. Quotient uniqueness
-- removes the truncation without selecting any representing syntax tree.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl)
import Cubical.HITs.PropositionalTruncation as Trunc
import StrongCombinatory as C
import CombinatoryTypeCodes as Types
import CombinatoryRepresentationFrames as Frames
import CombinatoryRepresentationExistence as Exists
import CombinatoryRepresentationGraph as Graph

move : ∀ {Γ Δ r} (p : Γ ≡ Δ) (D : C.Ty Δ r)
  → Types.TypeCode (Frames.pull-type p D) → Types.TypeCode D
move {Γ} {r = r} p = J
  (λ Δ p → (D : C.Ty Δ r) → Types.TypeCode (Frames.pull-type p D) → Types.TypeCode D)
  (λ D q → Types.transport-code (substRefl {B = λ Γ → C.Ty Γ r} D) q) p

abstract
  encode : ∀ {Γ r} (D : C.Ty Γ r) → Types.TypeCode D
  encode {Γ} D = Trunc.rec Exists.type-code-prop
    (λ F → move (Frames.world-path F) D (fst (Graph.types D F))) (Graph.contexts Γ)

code : ∀ {Γ r} → C.Ty Γ r → C.Tm Γ
code D = Types.term (encode D)

sorted : ∀ {Γ r} (D : C.Ty Γ r) → C.tyOf (code D) ≡ (zero , C.U r)
sorted D = Types.typed (encode D)

decoded : ∀ {Γ r} (D : C.Ty Γ r) → C.El r (code D) (sorted D) ≡ D
decoded D = Types.decodes (encode D)

code-decoded : ∀ {Γ r} (t : C.Tm Γ) (p : C.tyOf t ≡ (zero , C.U r))
  → code (C.El r t p) ≡ t
code-decoded {r = r} t p = C.code-reflect r (code (C.El r t p)) t
  (sorted (C.El r t p)) p (decoded (C.El r t p))

code-universe : ∀ {Γ} (r : Nat) → code (C.U {Γ = Γ} r) ≡ C.univ r
code-universe r = cong Types.term (Exists.type-code-prop (encode (C.U r)) (Types.universe-code r))

code-substitution : ∀ {Γ Δ r} (D : C.Ty Δ r) (σ : C.Sub Γ Δ)
  → code (C.subTy D σ) ≡ C.subTm (code D) σ
code-substitution D σ = cong Types.term
  (Exists.type-code-prop (encode (C.subTy D σ)) (Types.substitute-code (encode D) σ))
