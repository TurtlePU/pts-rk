{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRepresentedEquality where

-- The universe case has a literal common classifier. Decoding its new
-- represented equality gives type equality without cancelling products.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import StrongCombinatory as C
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as E
import CombinatoryLogical as Logical

codes : ∀ {n Γ} (ν : Fin n → C.Tm Γ) (A B : C.Codes.Code n) (r : Nat)
  (t u : C.Tm Γ) → C.Rep ν A t → C.Rep ν B u
  → E._≈_ (P.erase A) (P.erase B)
  → (pt : C.tyOf t ≡ (zero , C.U r)) (pu : C.tyOf u ≡ (zero , C.U r)) → t ≡ u
codes ν A B r t u rt ru e pt pu = C.represented-equality-guarded ν A B t u rt ru e (pt ∙ sym pu)

decoded : ∀ {n Γ} (ν : Fin n → C.Tm Γ) (A B : C.Codes.Code n) (r : Nat)
  (t u : C.Tm Γ) (rt : C.Rep ν A t) (ru : C.Rep ν B u)
  (e : E._≈_ (P.erase A) (P.erase B))
  (pt : C.tyOf t ≡ (zero , C.U r)) (pu : C.tyOf u ≡ (zero , C.U r))
  → C.El r t pt ≡ C.El r u pu
decoded ν A B r t u rt ru e pt pu = Logical.El-cong r (codes ν A B r t u rt ru e pt pu) pt pu
