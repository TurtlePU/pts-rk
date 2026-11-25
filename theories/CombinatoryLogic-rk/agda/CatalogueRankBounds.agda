{-# OPTIONS --cubical --safe --guardedness #-}
module CatalogueRankBounds where

-- Numerical bounds for the literal finite catalogue tables. These concern
-- rank/universe payloads, not typing derivations or semantic redex ranks.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma.Base using (_×_)
import CatalogueBasis as B
import CatalogueStages as S
import CombinatoryCodeHeight as H
private variable n R : Nat

Parameters : B.Atom → Nat → Set
Parameters (B.K a b) R = (a ≤ R) × (b ≤ R)
Parameters (B.P a b) R = (a ≤ R) × (b ≤ R)
Parameters (B.S a b c) R = (a ≤ R) × ((b ≤ R) × (c ≤ R))
Parameters (B.I1 a) R = a ≤ R
Parameters (B.I6 a b) R = (a ≤ R) × (b ≤ R)
Parameters (B.I7 a b) R = (a ≤ R) × (b ≤ R)
Parameters (B.P3 a b c) R = (a ≤ R) × ((b ≤ R) × (c ≤ R))

RanksBound : S.Ranks n → Nat → Set
RanksBound S.[] R = Unit
RanksBound (a S.∷ rs) R = (a ≤ R) × RanksBound rs R

private
  up : ∀ {a R} → a ≤ R → a ≤ suc R
  up p = ≤-trans p ≤-sucℕ
  one : (R : Nat) → 1 ≤ suc R
  one R = suc-≤-suc zero-≤

arity-bound : (h : B.Atom) → S.arity h ≤ 6
arity-bound (B.K a b) = 2 , refl
arity-bound (B.P a b) = 4 , refl
arity-bound (B.S a b c) = 0 , refl
arity-bound (B.I1 a) = 4 , refl
arity-bound (B.I6 a b) = 5 , refl
arity-bound (B.I7 a b) = 4 , refl
arity-bound (B.P3 a b c) = 5 , refl

index-bound : {n : Nat} (i : Fin n) → suc (S.index i) ≤ n
index-bound {zero} ()
index-bound {suc n} i = S.fin-cases (λ i → suc (S.index i) ≤ suc n) i
  (suc-≤-suc zero-≤) (λ j → suc-≤-suc (index-bound j))

domains : (h : B.Atom) → Parameters h R → RanksBound (S.domain-ranks h) (suc R)
domains (B.K a b) (pa , pb) = zero-≤ , zero-≤ , up pa , up pb , tt
domains (B.P a b) (pa , pb) = zero-≤ , suc-≤-suc pa , tt
domains (B.S a b c) (pa , pb , pc) = zero-≤ , suc-≤-suc pa ,
  H.max-least (suc-≤-suc pa) (suc-≤-suc pb) ,
  H.max-least (suc-≤-suc pa) (H.max-least (suc-≤-suc pb) (up pc)) ,
  H.max-least (suc-≤-suc pa) (up pb) , up pa , tt
domains (B.I1 a) pa = zero-≤ , up pa , tt
domains (B.I6 a b) (pa , pb) = zero-≤ , tt
domains (B.I7 a b) (pa , pb) = zero-≤ , up pa , tt
domains (B.P3 a b c) (pa , pb , pc) = zero-≤ , tt

tail : (h : B.Atom) → Parameters h R → S.tail-rank h ≤ R
tail (B.K a b) (pa , pb) = pa
tail (B.P a b) p = zero-≤
tail (B.S a b c) (pa , pb , pc) = pc
tail (B.I1 a) pa = pa
tail (B.I6 a b) p = zero-≤
tail (B.I7 a b) p = zero-≤
tail (B.P3 a b c) p = zero-≤

product : (rs : S.Ranks n) (r : Nat) → RanksBound rs R → r ≤ suc R
  → S.product-rank rs r ≤ suc R
product S.[] r p pr = pr
product (a S.∷ rs) r (pa , ps) pr = H.max-least (suc-≤-suc pa) (product rs r ps pr)

take : (rs : S.Ranks n) (k : Fin (suc n)) → RanksBound rs R → RanksBound (S.take-ranks rs k) R
take S.[] k p = S.fin-cases (λ k → RanksBound (S.take-ranks S.[] k) _) k tt (λ ())
take (a S.∷ rs) k (pa , ps) = S.fin-cases (λ k → RanksBound (S.take-ranks (a S.∷ rs) k) _) k
  tt (λ j → pa , take rs j ps)

suffix : (rs : S.Ranks n) (r : Nat) (e : Fin (suc n)) → RanksBound rs R → r ≤ suc R
  → S.suffix-rank rs r e ≤ suc R
suffix S.[] r e p pr = pr
suffix (a S.∷ rs) r e (pa , ps) pr = S.fin-cases (λ e → S.suffix-rank (a S.∷ rs) r e ≤ _) e
  (H.max-least (suc-≤-suc pa) (product rs r ps pr)) (λ j → suffix rs r j ps pr)

lookup : (rs : S.Ranks n) (i : Fin n) → RanksBound rs R → S.domain-rank rs i ≤ R
lookup S.[] () p
lookup (a S.∷ rs) i (pa , ps) = S.fin-cases (λ i → S.domain-rank (a S.∷ rs) i ≤ _) i
  pa (λ j → lookup rs j ps)

before : (rs : S.Ranks n) (i : Fin n) → RanksBound rs R → RanksBound (S.domain-prefix-ranks rs i) R
before S.[] () p
before (a S.∷ rs) i (pa , ps) = S.fin-cases (λ i → RanksBound (S.domain-prefix-ranks (a S.∷ rs) i) _) i
  tt (λ j → pa , before rs j ps)

rank : (h : B.Atom) → Parameters h R → B.rank h ≤ suc (suc R)
rank {R = R} (B.K a b) (pa , pb) = H.max-least (one (suc R))
  (H.max-least (one (suc R)) (H.max-least (up (suc-≤-suc pa))
    (H.max-least (up (suc-≤-suc pb)) (up (up pa)))))
rank (B.P a b) (pa , pb) = suc-≤-suc (suc-≤-suc pa)
rank {R = R} (B.S a b c) (pa , pb , pc) = H.max-least (one (suc R))
  (H.max-least (suc-≤-suc (suc-≤-suc pa))
    (H.max-least (suc-≤-suc (H.max-least (suc-≤-suc pa) (suc-≤-suc pb)))
      (H.max-least
        (suc-≤-suc (H.max-least (suc-≤-suc pa) (H.max-least (suc-≤-suc pb) (up pc))))
        (H.max-least (suc-≤-suc (H.max-least (suc-≤-suc pa) (up pb)))
          (up (H.max-least (suc-≤-suc pa) (up pc)))))))
rank {R = R} (B.I1 a) pa = H.max-least (one (suc R)) (H.max-least (up (suc-≤-suc pa)) (up (up pa)))
rank {R = R} (B.I6 a b) p = one (suc R)
rank (B.I7 a b) (pa , pb) = up (suc-≤-suc pa)
rank {R = R} (B.P3 a b c) p = one (suc R)
