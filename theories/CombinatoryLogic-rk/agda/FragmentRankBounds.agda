{-# OPTIONS --cubical --safe --guardedness #-}
module FragmentRankBounds where

-- Literal payload grades also control the derived finite catalogue ranks.
-- The ceiling is g+2, not g: product formation uses max (suc a) b.
-- This is a rank-table bound, not a claim that root rank bounds arbitrary
-- redexes or the sizes of normal forms.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
import CatalogueBasis as Basis
import CatalogueStages as Stage
import CatalogueRankBounds as Rank
import CombinatoryAnnotatedCode as A
import CombinatoryPrefixReannotation as Prefix
import CombinatoryCodeLevels as Levels
import CombinatoryCodeHeight as Height
import FragmentCodeBounds as Bound
private module Code = A.Syntax A.CatalogueAtom
private variable n g : Nat

ceiling : Nat → Nat
ceiling g = suc (suc g)

private
  widen : g ≤ ceiling g
  widen = ≤-trans ≤-sucℕ ≤-sucℕ

basis-ranks : (h : Basis.Atom) → Rank.Parameters h g
  → (Basis.rank h ≤ ceiling g) ×
    (Rank.RanksBound (Stage.domain-ranks h) (suc g) ×
    ((Stage.tail-rank h ≤ g) ×
     (∀ j → Stage.suffix-rank (Stage.domain-ranks h) (Stage.tail-rank h) j ≤ ceiling g)))
basis-ranks h p = Rank.rank h p , Rank.domains h p , Rank.tail h p ,
  λ j → Rank.suffix (Stage.domain-ranks h) (Stage.tail-rank h) j
    (Rank.domains h p) (≤-trans (Rank.tail h p) widen)

head-ranks : (h : Prefix.Head) → Levels.HeadBound g h
  → (∀ j → Stage.domain-rank (Prefix.ranks (Prefix.classifier h)) j ≤ ceiling g) ×
    (∀ j → Stage.suffix-rank (Prefix.ranks (Prefix.classifier h))
      (Prefix.tail-rank (Prefix.classifier h)) j ≤ ceiling g)
head-ranks h p = (λ j → Levels.rank-bound (Prefix.classifier h) j (Levels.classifier-bound h p)) ,
  (λ j → Levels.result-bound (Prefix.classifier h) j (Levels.classifier-bound h p))

atom-ranks : (h : A.CatalogueAtom) → Levels.AtomBound g h
  → (A.catalogue-rank h ≤ ceiling g) × Levels.Levels (ceiling g) (A.classifier-program h)
atom-ranks h p = Levels.catalogue-rank h p , Levels.classifier-levels h p

All : Nat → Code.Code n → Set
All r (Code.universe i) = i ≤ r
All r (Code.atom h) = Levels.AtomBound r h ×
  ((A.catalogue-rank h ≤ r) × Levels.Levels r (A.classifier-program h))
All r (Code.var i) = Unit
All r (Code.application a b D E f x) = (a ≤ r) × ((b ≤ r) ×
  ((max (suc a) b ≤ r) × (All r D × (All r E × (All r f × All r x)))))

all-ranks : (t : Code.Code n) → Levels.Levels g t → All (ceiling g) t
all-ranks (Code.universe i) p = ≤-trans p widen
all-ranks (Code.atom h) p = Levels.atom-monotone h widen p , atom-ranks h p
all-ranks (Code.var i) p = tt
all-ranks (Code.application a b D E f x) (pa , pb , pD , pE , pf , px) =
  ≤-trans pa widen , ≤-trans pb widen ,
  Height.max-least (≤-trans (suc-≤-suc pa) ≤-sucℕ) (≤-trans pb widen) ,
  all-ranks D pD , all-ranks E pE , all-ranks f pf , all-ranks x px

bounded-ranks : (t : Code.Code n) → Bound.measure t ≤ g → All (ceiling g) t
bounded-ranks t p = all-ranks t (Levels.levels-monotone t p (Bound.levels-bounded t))
