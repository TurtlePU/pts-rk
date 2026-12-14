{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRepresentedOriginal where

-- Conditional on the new finite-law quotient constructor, reflection aligns
-- BOTH the rank and the decoded source type. Every native raw typing below is
-- an actual original derivation, not a bidirectional checking judgment.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Foundations.Prelude using (J; Path)
import StrongCombinatory as C
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as E
import CombinatoryLiteralEqualityOriginal as Equality
import CombinatoryRepresentedEquality as Represented
import CombinatoryNativeAnnotations as Ann
import NativeTyping as Native
import NativePreservation as Preservation
import NativeConfluence as Confluence
import BoundedReduction as Raw

ranked-decoded : ∀ {n Γ} (ν : Fin n → C.Tm Γ) (A B : C.Codes.Code n)
  (t u : C.Tm Γ) (rt : C.Rep ν A t) (ru : C.Rep ν B u)
  → E._≈_ (P.erase A) (P.erase B)
  → {a b : Nat} → a ≡ b
  → (pt : C.tyOf t ≡ (zero , C.U a)) (pu : C.tyOf u ≡ (zero , C.U b))
  → (a , C.El a t pt) ≡ (b , C.El b u pu)
ranked-decoded ν A B t u rt ru eq {a} rank pt = J
  (λ b rank → (pu : C.tyOf u ≡ (zero , C.U b))
    → Path (C.RankedTy _) (a , C.El a t pt) (b , C.El b u pu))
  (λ pu i → a , Represented.decoded ν A B a t u rt ru eq pt pu i) rank

terms : ∀ {n Γ} {Ξ : Native.Context n}
  (ν : Fin n → C.Tm Γ) (A B : C.Codes.Code n) (t u : C.Tm Γ)
  → C.Rep ν A t → C.Rep ν B u
  → Native.WellFormed Ξ → Ann.Coherent Ξ A → Ann.Coherent Ξ B
  → Native.Beta (Ann.expand A) (Ann.expand B)
  → C.tyOf t ≡ C.tyOf u → t ≡ u
terms ν A B t u rt ru wf cA cB eq guard =
  C.represented-equality-guarded ν A B t u rt ru (Equality.complete wf cA cB eq) guard

types : ∀ {n Γ a b} {Ξ : Native.Context n}
  (ν : Fin n → C.Tm Γ) (A B : C.Codes.Code n) (t u : C.Tm Γ)
  → C.Rep ν A t → C.Rep ν B u
  → Native.WellFormed Ξ → Ann.Coherent Ξ A → Ann.Coherent Ξ B
  → Native.Typ Ξ (Ann.expand A) (Raw.U a) → Native.Typ Ξ (Ann.expand B) (Raw.U b)
  → Native.Beta (Ann.expand A) (Ann.expand B)
  → (pt : C.tyOf t ≡ (zero , C.U a)) (pu : C.tyOf u ≡ (zero , C.U b))
  → Path (C.RankedTy Γ) (a , C.El a t pt) (b , C.El b u pu)
types ν A B t u rt ru wf cA cB hA hB eq pt pu =
  ranked-decoded ν A B t u rt ru (Equality.complete wf cA cB eq)
    (Confluence.sort-injective (Preservation.type-stability wf hA hB eq)) pt pu

-- Ordinary raw typing supplies classifier equality via ORIGINAL subject
-- preservation and type uniqueness. Source classifier equality is a RESULT,
-- not an extra premise of this complete represented-term reflection lemma.
complete : ∀ {n Γ a b} {Ξ : Native.Context n}
  (ν : Fin n → C.Tm Γ) (s t A B : C.Codes.Code n) (u v d e : C.Tm Γ)
  → C.Rep ν s u → C.Rep ν t v → C.Rep ν A d → C.Rep ν B e
  → Native.WellFormed Ξ
  → Ann.Coherent Ξ s → Ann.Coherent Ξ t → Ann.Coherent Ξ A → Ann.Coherent Ξ B
  → Native.Typ Ξ (Ann.expand A) (Raw.U a) → Native.Typ Ξ (Ann.expand B) (Raw.U b)
  → Native.Typ Ξ (Ann.expand s) (Ann.expand A) → Native.Typ Ξ (Ann.expand t) (Ann.expand B)
  → Native.Beta (Ann.expand s) (Ann.expand t)
  → (pd : C.tyOf d ≡ (zero , C.U a)) (pe : C.tyOf e ≡ (zero , C.U b))
  → C.tyOf u ≡ (a , C.El a d pd) → C.tyOf v ≡ (b , C.El b e pe)
  → u ≡ v
complete ν s t A B u v d e ru rv rd re wf cs ct cA cB hA hB hs ht beta pd pe pu pv =
  terms ν s t u v ru rv wf cs ct beta
    (pu ∙ types ν A B d e rd re wf cA cB hA hB
      (Preservation.type-stability wf hs ht beta) pd pe ∙ sym pv)
