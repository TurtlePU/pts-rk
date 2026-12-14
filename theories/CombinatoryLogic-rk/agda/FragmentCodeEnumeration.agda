{-# OPTIONS --cubical --safe --guardedness #-}
module FragmentCodeEnumeration where

-- An exhaustive finite list of the ACTUAL annotated grammar. It contains
-- all bounded inputs, including ill-typed ones; no validity oracle or native
-- normalization is used. Duplicates and larger candidates are harmless.
open import PTSPrelude
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Empty as Empty using (⊥)
open import FragmentFiniteLists
import CatalogueBasis as B
import CatalogueStages as S
import CatalogueRankBounds as R
import CombinatoryAnnotatedCode as A
import CombinatoryCodeLevels as L
import CombinatoryFullMeasure as Full
import FragmentCodeBounds as Bound
module Code = A.Syntax A.CatalogueAtom

private
  pairs : Nat → Nat → List B.Atom
  pairs a b = B.K a b ∷ B.P a b ∷ B.I6 a b ∷ B.I7 a b ∷ []
  triples : Nat → Nat → Nat → List B.Atom
  triples a b c = B.S a b c ∷ B.P3 a b c ∷ []
  at-second : (r a b : Nat) → List B.Atom
  at-second r a b = pairs a b ++ bind (numbers r) (triples a b)
  at-first : (r a : Nat) → List B.Atom
  at-first r a = one (B.I1 a) ++ bind (numbers r) (at-second r a)

basis : Nat → List B.Atom
basis r = bind (numbers r) (at-first r)

basis-covers : (r : Nat) (h : B.Atom) → R.Parameters h r → h ∈ basis r
basis-covers r (B.K a b) (pa , pb) = bound (at-first r) (number r a pa)
  (there (bound (at-second r a) (number r b pb) (here refl)))
basis-covers r (B.P a b) (pa , pb) = bound (at-first r) (number r a pa)
  (there (bound (at-second r a) (number r b pb) (there (here refl))))
basis-covers r (B.S a b c) (pa , pb , pc) = bound (at-first r) (number r a pa)
  (there (bound (at-second r a) (number r b pb) (right (pairs a b) (bound (triples a b) (number r c pc) (here refl)))))
basis-covers r (B.I1 a) pa = bound (at-first r) (number r a pa) (here refl)
basis-covers r (B.I6 a b) (pa , pb) = bound (at-first r) (number r a pa)
  (there (bound (at-second r a) (number r b pb) (there (there (here refl)))))
basis-covers r (B.I7 a b) (pa , pb) = bound (at-first r) (number r a pa)
  (there (bound (at-second r a) (number r b pb) (there (there (there (here refl))))))
basis-covers r (B.P3 a b c) (pa , pb , pc) = bound (at-first r) (number r a pa)
  (there (bound (at-second r a) (number r b pb) (right (pairs a b) (bound (triples a b) (number r c pc) (there (here refl))))))

private
  fulls : B.Atom → List S.Scheme
  fulls h = map (S.full h) (indices (suc (S.arity h)))
  sorts : Nat → B.Atom → List S.Scheme
  sorts r h = bind (indices (suc (S.arity h))) λ k →
    bind (indices (suc (S.index k))) λ e → map (S.sort-tail h k e) (numbers r)
  domains : B.Atom → List S.Scheme
  domains h = bind (indices (S.arity h)) λ j →
    map (S.domain-prefix h j) (indices (suc (S.index j)))

schemes : Nat → B.Atom → List S.Scheme
schemes r h = fulls h ++ (sorts r h ++ domains h)

private
  full-covered : (r : Nat) (h : B.Atom) (e : _) → S.full h e ∈ schemes r h
  full-covered r h e = left (mapped (S.full h) (index e))
  sort-covered : (r : Nat) (h : B.Atom) (k : _) (e : _) (d : Nat)
    → d ≤ r → S.sort-tail h k e d ∈ schemes r h
  sort-covered r h k e d pd = right (fulls h) (left
    (bound (λ k → bind (indices (suc (S.index k))) (λ e → map (S.sort-tail h k e) (numbers r))) (index k)
      (bound (λ e → map (S.sort-tail h k e) (numbers r)) (index e) (mapped (S.sort-tail h k e) (number r d pd)))))
  domain-covered : (r : Nat) (h : B.Atom) (j : _) (e : _)
    → S.domain-prefix h j e ∈ schemes r h
  domain-covered r h j e = right (fulls h) (right (sorts r h)
    (bound _ (index j) (mapped (S.domain-prefix h j) (index e))))

label : B.Atom → A.CatalogueAtom
label (B.K a b) = A.base (A.K a b)
label (B.P a b) = A.base (A.P a b)
label (B.S a b c) = A.base (A.S a b c)
label (B.I1 a) = A.I1 a
label (B.I6 a b) = A.I6 a b
label (B.I7 a b) = A.I7 a b
label (B.P3 a b c) = A.P3 a b c

private
  at-basis : Nat → B.Atom → List A.CatalogueAtom
  at-basis r h = label h ∷ A.classifier h ∷ map A.stage (schemes r h)

atoms : Nat → List A.CatalogueAtom
atoms r = bind (basis r) (at-basis r)

private
  label-covered : (r : Nat) (h : B.Atom) → R.Parameters h r → label h ∈ atoms r
  label-covered r h ph = bound (at-basis r) (basis-covers r h ph) (here refl)

atoms-cover : (r : Nat) (h : A.CatalogueAtom) → L.AtomBound r h → h ∈ atoms r
atoms-cover r (A.base (A.K a b)) ph = label-covered r (B.K a b) ph
atoms-cover r (A.base (A.P a b)) ph = label-covered r (B.P a b) ph
atoms-cover r (A.base (A.S a b c)) ph = label-covered r (B.S a b c) ph
atoms-cover r (A.I1 a) ph = label-covered r (B.I1 a) ph
atoms-cover r (A.I6 a b) ph = label-covered r (B.I6 a b) ph
atoms-cover r (A.I7 a b) ph = label-covered r (B.I7 a b) ph
atoms-cover r (A.P3 a b c) ph = label-covered r (B.P3 a b c) ph
atoms-cover r (A.classifier h) ph = bound (at-basis r) (basis-covers r h ph) (there (here refl))
atoms-cover r (A.stage (S.full h e)) ph = bound (at-basis r) (basis-covers r h ph)
  (there (there (mapped A.stage (full-covered r h e))))
atoms-cover r (A.stage (S.sort-tail h k e d)) (ph , pd) = bound (at-basis r) (basis-covers r h ph)
  (there (there (mapped A.stage (sort-covered r h k e d pd))))
atoms-cover r (A.stage (S.domain-prefix h j e)) ph = bound (at-basis r) (basis-covers r h ph)
  (there (there (mapped A.stage (domain-covered r h j e))))

private
  applications : ∀ {n} → Nat → List (Code.Code n) → List (Code.Code n)
  applications r ts = bind (numbers r) λ a → bind (numbers r) λ b →
    bind ts λ D → bind ts λ E → bind ts λ f → map (Code.application a b D E f) ts
  app-covered : ∀ {n r} {ts : List (Code.Code n)} (a b : Nat) (D E f x : Code.Code n)
    → a ≤ r → b ≤ r → D ∈ ts → E ∈ ts → f ∈ ts → x ∈ ts
    → Code.application a b D E f x ∈ applications r ts
  app-covered {r = r} a b D E f x pa pb pD pE pf px =
    bound _ (number r a pa) (bound _ (number r b pb)
      (bound _ pD (bound _ pE (bound _ pf (mapped (Code.application a b D E f) px)))))

enumerate : (n r depth : Nat) → List (Code.Code n)
enumerate n r zero = []
enumerate n r (suc d) = map Code.universe (numbers r) ++
  (map Code.atom (atoms r) ++ (map Code.var (indices n) ++ applications r (enumerate n r d)))

complete : (n r d : Nat) (t : Code.Code n)
  → Full.size t ≤ d → L.Levels r t → t ∈ enumerate n r d
complete n r zero (Code.universe i) p q = Empty.rec (¬-<-zero p)
complete n r zero (Code.atom h) p q = Empty.rec (¬-<-zero p)
complete n r zero (Code.var i) p q = Empty.rec (¬-<-zero p)
complete n r zero (Code.application a b D E f x) p q = Empty.rec (¬-<-zero p)
complete n r (suc d) (Code.universe i) p q = left (mapped Code.universe (number r i q))
complete n r (suc d) (Code.atom h) p q = right (map Code.universe (numbers r)) (left {ys = map Code.var (indices n) ++ applications r (enumerate n r d)} (mapped Code.atom (atoms-cover r h q)))
complete n r (suc d) (Code.var i) p q = right (map Code.universe (numbers r)) (right (map Code.atom (atoms r)) (left {ys = applications r (enumerate n r d)} (mapped Code.var (index i))))
complete n r (suc d) (Code.application a b D E f x) p (pa , pb , pD , pE , pf , px) =
  right (map Code.universe (numbers r)) (right (map Code.atom (atoms r)) (right (map Code.var (indices n)) (app-covered a b D E f x pa pb
    (complete n r d D (pred-≤-pred (≤-trans (Full.application-domain-smaller a b D E f x) p)) pD)
    (complete n r d E (pred-≤-pred (≤-trans (Full.application-family-smaller a b D E f x) p)) pE)
    (complete n r d f (pred-≤-pred (≤-trans (Full.application-function-smaller a b D E f x) p)) pf)
    (complete n r d x (pred-≤-pred (≤-trans (Full.application-argument-smaller a b D E f x) p)) px))))

codes : (n g : Nat) → List (Code.Code n)
codes n g = enumerate n g g

covers : ∀ {n g} (t : Code.Code n) → Bound.measure t ≤ g → t ∈ codes n g
covers {n} {g} t p = complete n g g t (≤-trans (Bound.size-bounded t) p)
  (L.levels-monotone t p (Bound.levels-bounded t))
