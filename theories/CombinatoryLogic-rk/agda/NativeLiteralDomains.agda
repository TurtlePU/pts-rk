{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDomains where

-- All42 finite domain-prefix positions, with no supplied replacement family.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (tt)
import CatalogueBasis as B
import CatalogueStages as St
import NativeLiteralReplacement as Rep
import NativeLiteralCanonicalReplacement as Earlier
import NativeLiteralSFifthDomains as Fifth
import NativeLiteralNonSDomains as NonS

S-domain : (a b c : Nat) (j : Fin 6) (e : Fin (suc (St.index j))) → Rep.Program (St.domain-prefix (B.S a b c) j e)
S-domain a b c j = St.fin-cases (λ j → (e : Fin (suc (St.index j))) → Rep.Program (St.domain-prefix (B.S a b c) j e)) j
  (λ e → Earlier.S-domain a b c fzero e tt)
  (λ j1 → St.fin-cases (λ j1 → (e : Fin (suc (St.index (fsuc j1)))) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc j1) e)) j1
  (λ e → Earlier.S-domain a b c (fsuc fzero) e tt)
  (λ j2 → St.fin-cases (λ j2 → (e : Fin (suc (St.index (fsuc (fsuc j2))))) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc j2)) e)) j2
  (λ e → Earlier.S-domain a b c (fsuc (fsuc fzero)) e tt)
  (λ j3 → St.fin-cases (λ j3 → (e : Fin (suc (St.index (fsuc (fsuc (fsuc j3)))))) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc j3))) e)) j3
  (λ e → Earlier.S-domain a b c (fsuc (fsuc (fsuc fzero))) e tt)
  (λ j4 → St.fin-cases (λ j4 → (e : Fin (suc (St.index (fsuc (fsuc (fsuc (fsuc j4))))))) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc (fsuc j4)))) e)) j4
  (λ e → Earlier.S-domain a b c (fsuc (fsuc (fsuc (fsuc fzero)))) e tt)
  (λ j5 → St.fin-cases (λ j5 → (e : Fin (suc (St.index (fsuc (fsuc (fsuc (fsuc (fsuc j5)))))))) → Rep.Program (St.domain-prefix (B.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc j5))))) e)) j5
  (λ e → Fifth.certificate a b c e)
  (λ ()))))))

domain : (h : B.Atom) (j : Fin (St.arity h)) (e : Fin (suc (St.index j))) → Rep.Program (St.domain-prefix h j e)
domain (B.K a b) j e = NonS.K-certificate a b j e
domain (B.P a b) j e = NonS.P-certificate a b j e
domain (B.S a b c) j e = S-domain a b c j e
domain (B.I1 a) j e = NonS.I1-certificate a j e
domain (B.I6 a b) j e = NonS.I6-certificate a b j e
domain (B.I7 a b) j e = NonS.I7-certificate a b j e
domain (B.P3 a b c) j e = NonS.P3-certificate a b c j e
