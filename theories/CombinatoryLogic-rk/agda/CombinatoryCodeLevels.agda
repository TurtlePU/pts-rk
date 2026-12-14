{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCodeLevels where

-- Bounds on ALL numerical rank/universe fields of annotated code. Finite
-- exposure indices are separately bounded by the six-slot catalogue arity.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import CatalogueBasis as B
import CatalogueStages as S
import CatalogueRankBounds as R
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryPrefixReannotation as P
private module T = A.Syntax A.CatalogueAtom
private variable n r s : Nat

parameters-monotone : (h : B.Atom) → r ≤ s → R.Parameters h r → R.Parameters h s
parameters-monotone (B.K a b) p (pa , pb) = ≤-trans pa p , ≤-trans pb p
parameters-monotone (B.P a b) p (pa , pb) = ≤-trans pa p , ≤-trans pb p
parameters-monotone (B.S a b c) p (pa , pb , pc) = ≤-trans pa p , ≤-trans pb p , ≤-trans pc p
parameters-monotone (B.I1 a) p pa = ≤-trans pa p
parameters-monotone (B.I6 a b) p (pa , pb) = ≤-trans pa p , ≤-trans pb p
parameters-monotone (B.I7 a b) p (pa , pb) = ≤-trans pa p , ≤-trans pb p
parameters-monotone (B.P3 a b c) p (pa , pb , pc) = ≤-trans pa p , ≤-trans pb p , ≤-trans pc p

SchemeBound : Nat → S.Scheme → Set
SchemeBound r (S.full h e) = R.Parameters h r
SchemeBound r (S.sort-tail h k e d) = R.Parameters h r × (d ≤ r)
SchemeBound r (S.domain-prefix h j e) = R.Parameters h r

scheme-monotone : (h : S.Scheme) → r ≤ s → SchemeBound r h → SchemeBound s h
scheme-monotone (S.full h e) p q = parameters-monotone h p q
scheme-monotone (S.sort-tail h k e d) p (q , pd) = parameters-monotone h p q , ≤-trans pd p
scheme-monotone (S.domain-prefix h j e) p q = parameters-monotone h p q

AtomBound : Nat → A.CatalogueAtom → Set
AtomBound r (A.base (A.K a b)) = R.Parameters (B.K a b) r
AtomBound r (A.base (A.P a b)) = R.Parameters (B.P a b) r
AtomBound r (A.base (A.S a b c)) = R.Parameters (B.S a b c) r
AtomBound r (A.classifier h) = R.Parameters h r
AtomBound r (A.stage s) = SchemeBound r s
AtomBound r (A.I1 a) = R.Parameters (B.I1 a) r
AtomBound r (A.I6 a b) = R.Parameters (B.I6 a b) r
AtomBound r (A.I7 a b) = R.Parameters (B.I7 a b) r
AtomBound r (A.P3 a b c) = R.Parameters (B.P3 a b c) r

atom-monotone : (h : A.CatalogueAtom) → r ≤ s → AtomBound r h → AtomBound s h
atom-monotone (A.base (A.K a b)) = parameters-monotone (B.K a b)
atom-monotone (A.base (A.P a b)) = parameters-monotone (B.P a b)
atom-monotone (A.base (A.S a b c)) = parameters-monotone (B.S a b c)
atom-monotone (A.classifier h) = parameters-monotone h
atom-monotone (A.stage h) = scheme-monotone h
atom-monotone (A.I1 a) = parameters-monotone (B.I1 a)
atom-monotone (A.I6 a b) = parameters-monotone (B.I6 a b)
atom-monotone (A.I7 a b) = parameters-monotone (B.I7 a b)
atom-monotone (A.P3 a b c) = parameters-monotone (B.P3 a b c)

Levels : Nat → T.Code n → Set
Levels r (T.universe i) = i ≤ r
Levels r (T.atom h) = AtomBound r h
Levels r (T.var i) = Unit
Levels r (T.application a b D E f x) = (a ≤ r) × ((b ≤ r) ×
  (Levels r D × (Levels r E × (Levels r f × Levels r x))))

levels-monotone : (t : T.Code n) → r ≤ s → Levels r t → Levels s t
levels-monotone (T.universe i) p q = ≤-trans q p
levels-monotone (T.atom h) p q = atom-monotone h p q
levels-monotone (T.var i) p q = tt
levels-monotone (T.application a b D E f x) p (pa , pb , pD , pE , pf , px) =
  ≤-trans pa p , ≤-trans pb p , levels-monotone D p pD , levels-monotone E p pE ,
  levels-monotone f p pf , levels-monotone x p px

HeadBound : Nat → P.Head → Set
HeadBound r (P.original h) = R.Parameters h r
HeadBound r (P.scheme h) = SchemeBound r h

head-monotone : (h : P.Head) → r ≤ s → HeadBound r h → HeadBound s h
head-monotone (P.original h) = parameters-monotone h
head-monotone (P.scheme h) = scheme-monotone h

label-bound : (h : P.Head) → HeadBound r h → AtomBound r (P.label h)
label-bound (P.original (B.K a b)) p = p
label-bound (P.original (B.P a b)) p = p
label-bound (P.original (B.S a b c)) p = p
label-bound (P.original (B.I1 a)) p = p
label-bound (P.original (B.I6 a b)) p = p
label-bound (P.original (B.I7 a b)) p = p
label-bound (P.original (B.P3 a b c)) p = p
label-bound (P.scheme h) p = p

private
  up : ∀ {a r} → a ≤ r → a ≤ suc r
  up p = ≤-trans p ≤-sucℕ
  up-two : (r : Nat) → r ≤ suc (suc r)
  up-two r = up ≤-sucℕ

ClassifierBound : Nat → P.Classifier → Set
ClassifierBound r (P.original-type h) = R.Parameters h r
ClassifierBound r (P.prefix-sort h k d) = R.Parameters h r × (d ≤ suc (suc r))

classifier-bound : (h : P.Head) → HeadBound r h → ClassifierBound r (P.classifier h)
classifier-bound (P.original h) p = p
classifier-bound (P.scheme (S.full h e)) p = p ,
  R.suffix (S.domain-ranks h) (S.tail-rank h) e (R.domains h p) (up (up (R.tail h p)))
classifier-bound (P.scheme (S.sort-tail h k e d)) (p , pd) = p ,
  R.suffix (S.take-ranks (S.domain-ranks h) k) zero e (R.take (S.domain-ranks h) k (R.domains h p)) zero-≤
classifier-bound (P.scheme (S.domain-prefix h j e)) p = p ,
  R.suffix (S.domain-prefix-ranks (S.domain-ranks h) j) (S.domain-rank (S.domain-ranks h) j) e
    (R.before (S.domain-ranks h) j (R.domains h p)) (up (R.lookup (S.domain-ranks h) j (R.domains h p)))

classifier-domains : (c : P.Classifier) → ClassifierBound r c → R.RanksBound (P.ranks c) (suc r)
classifier-domains (P.original-type h) p = R.domains h p
classifier-domains (P.prefix-sort h k d) (p , pd) = R.take (S.domain-ranks h) k (R.domains h p)
classifier-tail : (c : P.Classifier) → ClassifierBound r c → P.tail-rank c ≤ r
classifier-tail (P.original-type h) p = R.tail h p
classifier-tail (P.prefix-sort h k d) p = zero-≤

domain-bound : (c : P.Classifier) (j : Fin (P.arity c)) → ClassifierBound r c → HeadBound (suc (suc r)) (P.domain c j)
domain-bound {r = r} (P.original-type h) j p = parameters-monotone h (up-two r) p
domain-bound {r = r} (P.prefix-sort h k d) j (p , pd) = parameters-monotone h (up-two r) p
family-bound : (c : P.Classifier) (j : Fin (P.arity c)) → ClassifierBound r c → HeadBound (suc (suc r)) (P.family c j)
family-bound {r = r} (P.original-type h) j p = parameters-monotone h (up-two r) p
family-bound {r = r} (P.prefix-sort h k d) j (p , pd) = parameters-monotone h (up-two r) p , pd

rank-bound : (c : P.Classifier) (j : Fin (P.arity c)) → ClassifierBound r c → S.domain-rank (P.ranks c) j ≤ suc (suc r)
rank-bound c j p = up (R.lookup (P.ranks c) j (classifier-domains c p))
result-bound : (c : P.Classifier) (j : Fin (suc (P.arity c))) → ClassifierBound r c
  → S.suffix-rank (P.ranks c) (P.tail-rank c) j ≤ suc (suc r)
result-bound c j p = R.suffix (P.ranks c) (P.tail-rank c) j (classifier-domains c p) (up (up (classifier-tail c p)))

ArgumentsBound : Nat → P.Arguments n → Set
ArgumentsBound s P.empty = Unit
ArgumentsBound s (P.snoc xs x) = ArgumentsBound s xs × Levels s x

private
  MaybeLevels : Nat → Maybe (T.Code n) → Set
  MaybeLevels s nothing = Unit
  MaybeLevels s (just t) = Levels s t

  choose-levels : {X : Set} (m : Maybe X) (f : X → Maybe (T.Code n))
    → (∀ x → MaybeLevels s (f x)) → MaybeLevels s (P.choose m f)
  choose-levels nothing f p = tt
  choose-levels (just x) f p = p x

  join-levels : (a b : Nat) (D E f : Maybe (T.Code n)) (x : T.Code n)
    → a ≤ s → b ≤ s → MaybeLevels s D → MaybeLevels s E → MaybeLevels s f → Levels s x
    → MaybeLevels s (P.join a b D E f x)
  join-levels a b nothing E f x pa pb pD pE pf px = tt
  join-levels a b (just D) nothing f x pa pb pD pE pf px = tt
  join-levels a b (just D) (just E) nothing x pa pb pD pE pf px = tt
  join-levels a b (just D) (just E) (just f) x pa pb pD pE pf px = pa , pb , pD , pE , pf , px

  prefix-shift : (l r : Nat) → l · 2 + suc (suc r) ≡ suc l · 2 + r
  prefix-shift l r = solveℕ!

  annotate-levels : (h : P.Head) (xs : P.Arguments n) → HeadBound r h
    → P.length xs · 2 + r ≤ s → ArgumentsBound s xs → MaybeLevels s (P.annotate h xs)
  annotate-levels h P.empty ph p ps = label-bound h (head-monotone h p ph)
  annotate-levels {r = r} {s = s} h (P.snoc xs x) ph p (ps , px) =
    choose-levels (P.position (P.arity (P.classifier h)) (P.length xs)) _ λ j →
      join-levels (S.domain-rank (P.ranks (P.classifier h)) j)
        (S.suffix-rank (P.ranks (P.classifier h)) (P.tail-rank (P.classifier h)) (fsuc j))
        (P.annotate (P.domain (P.classifier h) j) xs)
        (P.annotate (P.family (P.classifier h) j) xs) (P.annotate h xs) x
        (≤-trans (rank-bound (P.classifier h) j cb) room)
        (≤-trans (result-bound (P.classifier h) (fsuc j) cb) room)
        (annotate-levels (P.domain (P.classifier h) j) xs (domain-bound (P.classifier h) j cb) smaller ps)
        (annotate-levels (P.family (P.classifier h) j) xs (family-bound (P.classifier h) j cb) smaller ps)
        (annotate-levels h xs (head-monotone h (up-two r) ph) smaller ps) px
    where
    cb = classifier-bound h ph
    room : suc (suc r) ≤ s
    room = ≤-trans (suc-≤-suc (suc-≤-suc ≤SumRight)) p
    smaller : P.length xs · 2 + suc (suc r) ≤ s
    smaller = subst (_≤ s) (sym (prefix-shift (P.length xs) r)) p

  extract-levels : (d : T.Code n) (m : Maybe (T.Code n))
    → Levels s d → MaybeLevels s m → Levels s (P.extract d m)
  extract-levels d nothing pd pm = pd
  extract-levels d (just t) pd pm = pm

prefix-levels : (h : P.Head) (xs : P.Arguments n) → HeadBound r h
  → P.length xs · 2 + r ≤ s → ArgumentsBound s xs → Levels s (P.annotated h xs)
prefix-levels h xs ph p ps = extract-levels (T.atom (P.label h)) (P.annotate h xs)
  (label-bound h (head-monotone h (≤-trans ≤SumRight p) ph)) (annotate-levels h xs ph p ps)


scheme-rank : (h : S.Scheme) → SchemeBound r h → S.type-rank h ≤ suc (suc r)
scheme-rank (S.full h e) p = R.product (S.take-ranks (S.domain-ranks h) e) zero
  (R.take (S.domain-ranks h) e (R.domains h p)) zero-≤
scheme-rank (S.sort-tail h k e d) (p , pd) = R.product (S.take-ranks (S.take-ranks (S.domain-ranks h) k) e) zero
  (R.take (S.take-ranks (S.domain-ranks h) k) e (R.take (S.domain-ranks h) k (R.domains h p))) zero-≤
scheme-rank (S.domain-prefix h j e) p = R.product (S.take-ranks (S.domain-prefix-ranks (S.domain-ranks h) j) e) zero
  (R.take (S.domain-prefix-ranks (S.domain-ranks h) j) e (R.before (S.domain-ranks h) j (R.domains h p))) zero-≤

catalogue-rank : (h : A.CatalogueAtom) → AtomBound r h → A.catalogue-rank h ≤ suc (suc r)
catalogue-rank (A.base (A.K a b)) = R.rank (B.K a b)
catalogue-rank (A.base (A.P a b)) = R.rank (B.P a b)
catalogue-rank (A.base (A.S a b c)) = R.rank (B.S a b c)
catalogue-rank (A.classifier h) p = zero-≤
catalogue-rank (A.stage h) = scheme-rank h
catalogue-rank (A.I1 a) = R.rank (B.I1 a)
catalogue-rank (A.I6 a b) = R.rank (B.I6 a b)
catalogue-rank (A.I7 a b) = R.rank (B.I7 a b)
catalogue-rank (A.P3 a b c) = R.rank (B.P3 a b c)

scheme-classifier : (h : S.Scheme) → SchemeBound r h → SchemeBound (suc (suc r)) (S.classifier-code h)
scheme-classifier {r = r} (S.full h e) p = parameters-monotone h (up-two r) p ,
  R.suffix (S.domain-ranks h) (S.tail-rank h) e (R.domains h p) (up (up (R.tail h p)))
scheme-classifier {r = r} (S.sort-tail h k e d) (p , pd) = parameters-monotone h (up-two r) p ,
  R.suffix (S.take-ranks (S.domain-ranks h) k) zero e (R.take (S.domain-ranks h) k (R.domains h p)) zero-≤
scheme-classifier {r = r} (S.domain-prefix h j e) p = parameters-monotone h (up-two r) p ,
  R.suffix (S.domain-prefix-ranks (S.domain-ranks h) j) (S.domain-rank (S.domain-ranks h) j) e
    (R.before (S.domain-ranks h) j (R.domains h p)) (up (R.lookup (S.domain-ranks h) j (R.domains h p)))

classifier-levels : (h : A.CatalogueAtom) → AtomBound r h → Levels (suc (suc r)) (A.classifier-program h)
classifier-levels {r = r} (A.base (A.K a b)) = parameters-monotone (B.K a b) (up-two r)
classifier-levels {r = r} (A.base (A.P a b)) = parameters-monotone (B.P a b) (up-two r)
classifier-levels {r = r} (A.base (A.S a b c)) = parameters-monotone (B.S a b c) (up-two r)
classifier-levels (A.classifier h) = R.rank h
classifier-levels (A.stage h) = scheme-classifier h
classifier-levels {r = r} (A.I1 a) = parameters-monotone (B.I1 a) (up-two r)
classifier-levels {r = r} (A.I6 a b) = parameters-monotone (B.I6 a b) (up-two r)
classifier-levels {r = r} (A.I7 a b) = parameters-monotone (B.I7 a b) (up-two r)
classifier-levels {r = r} (A.P3 a b c) = parameters-monotone (B.P3 a b c) (up-two r)

rename-levels : ∀ {m n} (ρ : Fin m → Fin n) (t : T.Code m) → Levels r t → Levels r (T.rename ρ t)
rename-levels ρ (T.universe i) p = p
rename-levels ρ (T.atom h) p = p
rename-levels ρ (T.var i) p = tt
rename-levels ρ (T.application a b D E f x) (pa , pb , pD , pE , pf , px) =
  pa , pb , rename-levels ρ D pD , rename-levels ρ E pE , rename-levels ρ f pf , rename-levels ρ x px

-- One bracket abstraction raises the largest literal numerical field by
-- at most ten. Recursive source applications share the SAME input bound:
-- the bound does not grow with their depth or the rebuilt prefix size.
compile-fixed-levels : (Γ : C.Context n) (a : Nat) (D : T.Code n) (body : T.Code (suc n))
  → a ≤ r → Levels r D → (∀ i → (fst (Γ i) ≤ r) × Levels r (snd (Γ i)))
  → Levels r body → Levels (10 + r) (C.compile-fixed Γ a D body)
compile-fixed-levels {r = r} Γ a D (T.universe i) pa pD pΓ pi =
  prefix-levels (P.original (B.K zero a))
    (P.snoc (P.snoc (P.snoc P.empty (T.universe zero)) D) (T.universe i))
    (zero-≤ , pa) (4 , refl)
    (((tt , zero-≤) , levels-monotone D (10 , refl) pD) , ≤-trans pi (10 , refl))
compile-fixed-levels {r = r} Γ a D (T.atom h) pa pD pΓ ph =
  prefix-levels (P.original (B.K (A.catalogue-rank h) a))
    (P.snoc (P.snoc (P.snoc P.empty (T.rename (λ ()) (A.classifier-program h))) D) (T.atom h))
    (catalogue-rank h ph , up (up pa)) (2 , refl)
    (((tt , rename-levels (λ ()) (A.classifier-program h)
      (levels-monotone (A.classifier-program h) (8 , refl) (classifier-levels h ph)))
      , levels-monotone D (10 , refl) pD) , atom-monotone h (10 , refl) ph)
compile-fixed-levels {r = r} Γ a D (T.var i) pa pD pΓ pi = S.fin-cases
  (λ i → Levels (10 + r) (C.compile-fixed Γ a D (T.var i))) i
  (prefix-levels (P.original (B.I1 a)) (P.snoc P.empty D) pa (8 , refl)
    (tt , levels-monotone D (10 , refl) pD))
  (λ j → prefix-levels (P.original (B.K (fst (Γ j)) a))
    (P.snoc (P.snoc (P.snoc P.empty (snd (Γ j))) D) (T.var j))
    (fst (pΓ j) , pa) (4 , refl)
    (((tt , levels-monotone (snd (Γ j)) (10 , refl) (snd (pΓ j)))
      , levels-monotone D (10 , refl) pD) , tt))
compile-fixed-levels {r = r} Γ a D (T.application b c E F f x) pa pD pΓ (pb , pc , pE , pF , pf , px) =
  prefix-levels (P.original (B.S a b c))
    (P.snoc (P.snoc (P.snoc (P.snoc (P.snoc P.empty D)
      (C.compile-fixed Γ a D E)) (C.compile-fixed Γ a D F)) (C.compile-fixed Γ a D f)) (C.compile-fixed Γ a D x))
    (pa , pb , pc) ≤-refl
    (((((tt , levels-monotone D (10 , refl) pD)
      , compile-fixed-levels Γ a D E pa pD pΓ pE)
      , compile-fixed-levels Γ a D F pa pD pΓ pF)
      , compile-fixed-levels Γ a D f pa pD pΓ pf)
      , compile-fixed-levels Γ a D x pa pD pΓ px)
