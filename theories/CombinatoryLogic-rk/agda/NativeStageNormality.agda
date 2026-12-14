{-# OPTIONS --cubical --safe --guardedness #-}
module NativeStageNormality where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (tt)
import BoundedReduction as R
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeCatalogueTelescope as T
import NativeCombinators as A
private variable n k r : Nat

Normal : {rs : St.Ranks k} → T.Telescope n rs r → Set
Normal ts = R.Normal (T.term ts)

cut-normal : {rs : St.Ranks k} (ts : T.Telescope n rs r) → Normal ts
  → (j : Fin (suc k)) (d : Nat) → Normal (T.cut ts j d)
cut-normal {r = r} (T.end t) nt j d = St.fin-cases
  (λ j → Normal (T.cut (T.end {r = r} t) j d)) j tt (λ ())
cut-normal {rs = a St.∷ rs} (T.bind A ts) (nA , nts) j d = St.fin-cases
  (λ j → Normal (T.cut (T.bind {a = a} A ts) j d)) j tt
  (λ q → nA , cut-normal ts nts q d)

domain-normal : {rs : St.Ranks k} (ts : T.Telescope n rs r) → Normal ts
  → (j : Fin k) → Normal (T.domain-telescope ts j)
domain-normal (T.end t) nt ()
domain-normal {rs = a St.∷ rs} (T.bind A ts) (nA , nts) j = St.fin-cases
  (λ j → Normal (T.domain-telescope (T.bind {a = a} A ts) j)) j nA
  (λ q → nA , domain-normal ts nts q)

exposed-normal : {rs : St.Ranks k} (ts : T.Telescope n rs r) → Normal ts
  → (e : Fin (suc k)) → R.Normal (T.exposed ts e)
exposed-normal (T.end t) nt e = nt
exposed-normal {rs = a St.∷ rs} (T.bind A ts) (nA , nts) e = St.fin-cases
  (λ e → R.Normal (T.exposed (T.bind {a = a} A ts) e)) e (nA , nts)
  (λ q → nA , exposed-normal ts nts q)

exposed-type-normal : {rs : St.Ranks k} (ts : T.Telescope n rs r) → Normal ts
  → (e : Fin (suc k)) → R.Normal (T.exposed-type ts e)
exposed-type-normal {r = r} {rs = rs} ts nt e = subst R.Normal (sym (T.type-as-prefix ts e))
  (cut-normal ts nt e (St.suffix-rank rs r e))

fixed-normal : (h : Basis.Atom) → Normal (T.fixed {n} h)
fixed-normal {n = n} (Basis.K a b) = A.KType-normal {n} a b
fixed-normal {n = n} (Basis.P a b) = A.PType-normal {n} a b
fixed-normal {n = n} (Basis.S a b c) = A.SType-normal {n} a b c
fixed-normal (Basis.I1 a) = tt , tt , tt
fixed-normal (Basis.I6 a b) = tt , tt
fixed-normal (Basis.I7 a b) = tt , tt , tt
fixed-normal {n = n} (Basis.P3 a b c) = tt , tt

subject-normal : (s : St.Scheme) → R.Normal (T.subject {n} s)
subject-normal (St.full h e) = exposed-normal (T.fixed h) (fixed-normal h) e
subject-normal (St.sort-tail h j e d) = exposed-normal (T.cut (T.fixed h) j d)
  (cut-normal (T.fixed h) (fixed-normal h) j d) e
subject-normal (St.domain-prefix h j e) = exposed-normal (T.domain-telescope (T.fixed h) j)
  (domain-normal (T.fixed h) (fixed-normal h) j) e

type-normal : (s : St.Scheme) → R.Normal (T.declared-type {n} s)
type-normal (St.full h e) = exposed-type-normal (T.fixed h) (fixed-normal h) e
type-normal (St.sort-tail h j e d) = exposed-type-normal (T.cut (T.fixed h) j d)
  (cut-normal (T.fixed h) (fixed-normal h) j d) e
type-normal (St.domain-prefix h j e) = exposed-type-normal (T.domain-telescope (T.fixed h) j)
  (domain-normal (T.fixed h) (fixed-normal h) j) e
