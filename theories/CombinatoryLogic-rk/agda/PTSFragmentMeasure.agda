{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentMeasure where

-- A cofinal diagonal grade counts every numerical field and every annotated
-- code child, as well as the entire declaration telescope. No proof history
-- or original typing derivation is part of the stored computational payload.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import PTSNormal as P
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedSubstitutions as S
import CombinatoryNormalContextData as D
import CombinatoryAnnotatedCode as A
import CombinatoryCodePayload as Payload
import FragmentCodeBounds as Bound
private module T = A.Syntax A.CatalogueAtom
private variable n m r : Nat
private variable Γ Δ : P.Con

telescope : D.Telescope n → Nat
telescope = Bound.telescope-measure

context : P.Con → Nat
context Γ = telescope (G.Con.telescope (snd Γ))

type : P.Ty Γ r → Nat
type {r = r} A = max r (Payload.size (G.Ty.code A))

term : {A : P.Ty Γ r} → P.TmAt Γ A → Nat
term t = Payload.size (G.Tm.code t)

value : P.Tm Γ → Nat
value t = max (type (G.Value.type t)) (term (G.Value.term t))

images : (Fin m → T.Code n) → Nat
images {m = zero} σ = zero
images {m = suc m} σ = max (Payload.size (σ fzero)) (images (λ i → σ (fsuc i)))

substitution : P.Sub Γ Δ → Nat
substitution σ = images (S.Sub.images σ)
