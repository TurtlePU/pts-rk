{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryTypedPackages where

-- A typed telescope package transports the actual source domains and tail
-- together. Only the fixed-head caller constructs packages for quotation.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (Maybe; just)
import StrongCombinatory as C
import CatalogueStages as St
import CombinatoryPrefixReannotation as P
import CombinatoryHeadTyping as H
open C.Catalogue using (Telescope; end; fold; prefix; remaining)

record Package (Γ : C.Con) : Set where
  constructor pack
  field
    count : Nat
    ranks : St.Ranks count
    telescope : Telescope Γ ranks
    rank : Nat
    tail : C.Ty (end telescope) rank
open Package public

from : ∀ {Γ n r} {rs : St.Ranks n} (T : Telescope Γ rs)
  → C.Ty (end T) r → Package Γ
from {n = n} {r = r} {rs = rs} T D = pack n rs T r D

context : ∀ {Γ} → Package Γ → C.Con
context Q = end (telescope Q)

folded : ∀ {Γ} → Package Γ → C.RankedTy Γ
folded Q = St.product-rank (ranks Q) (rank Q) , fold (telescope Q) (tail Q)

partial : (c : P.Classifier) → Fin (suc (P.arity c)) → Package C.empty
partial c e = from (prefix (H.telescope c) e) (remaining (H.telescope c) (H.tail c) e)

at : P.Classifier → Nat → Maybe (Package C.empty)
at c q = P.choose (P.position (suc (P.arity c)) q) (λ e → just (partial c e))
