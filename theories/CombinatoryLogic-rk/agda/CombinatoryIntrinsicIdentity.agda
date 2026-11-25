{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicIdentity where

-- Identity substitution has exact finite code and independently derived
-- certificate; no original Native.Typ or source model is imported.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import BoundedReduction as Raw
import CombinatoryAnnotatedCode as A
import CombinatoryIntrinsicCertificates as C
import CombinatoryExpansionTyping as E
import CombinatoryExpansionSubstitutions as Sub
private module Code = A.Syntax A.CatalogueAtom
private variable n m : Nat

identity-images-from : (m : Nat) → (Fin m → Fin n) → C.Images n m
identity-images-from zero ρ = C.nil
identity-images-from (suc m) ρ = C.cons (Code.var (ρ fzero))
  (identity-images-from m (λ i → ρ (fsuc i)))
identity-images : (n : Nat) → C.Images n n
identity-images n = identity-images-from n (λ i → i)
identity-lookup-from : (m : Nat) (ρ : Fin m → Fin n) (i : Fin m)
  → C.at (identity-images-from m ρ) i ≡ Code.var (ρ i)
identity-lookup-from zero ρ ()
identity-lookup-from (suc m) ρ i = St.fin-cases
  (λ i → C.at (identity-images-from (suc m) ρ) i ≡ Code.var (ρ i)) i
  refl (identity-lookup-from m (λ j → ρ (fsuc j)))
identity-lookup : (i : Fin n) → C.at (identity-images n) i ≡ Code.var i
identity-lookup {n} = identity-lookup-from n (λ i → i)

expanded : (m : Nat) (ρ : Fin m → Fin n)
  → C.images (identity-images-from m ρ) ≡ Sub.images m (λ i → Raw.var (ρ i))
expanded zero ρ = refl
expanded (suc m) ρ = cong (E.cons (Raw.var (ρ fzero))) (expanded m (λ i → ρ (fsuc i)))
coherent : (Γ : C.Context n) (m : Nat) (ρ : Fin m → Fin n)
  → C.CoherentImages Γ (identity-images-from m ρ)
coherent Γ zero ρ = C.nil
coherent Γ (suc m) ρ = C.cons (C.free (ρ fzero)) (coherent Γ m (λ i → ρ (fsuc i)))

identity-certificate : {Γ : C.Context n} → C.Good Γ → C.Sub Γ Γ (identity-images n)
identity-certificate {n} {Γ} good = C.sub good good (coherent Γ n (λ i → i))
  (subst (E.Substitution (C.context Γ) (C.context Γ)) (sym (expanded n (λ i → i))) (Sub.identity (C.context Γ)))
