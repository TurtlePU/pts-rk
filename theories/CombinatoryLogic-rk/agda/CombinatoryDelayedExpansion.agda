{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedExpansion where

-- Proof-side expansion of delayed data. Pi/lambda shapes remain witnesses;
-- the computational carrier is still CombinatoryDelayedSyntax. This module
-- contains no native typing, normalization or quotient premise.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as Raw
import CombinatoryExpansionTyping as E
import CombinatoryIntrinsicCertificates as Old
import CombinatoryDelayedSyntax as D
private variable n m l : Nat

tabulate : (m : Nat) → (Fin m → E.Shape n) → E.Images n m
tabulate zero σ = E.nil
tabulate (suc m) σ = E.cons (σ fzero) (tabulate m (λ i → σ (fsuc i)))

map : (Fin m → E.Shape n) → E.Images m l → E.Images n l
map σ E.nil = E.nil
map σ (E.cons t τ) = E.cons (Raw.replace σ t) (map σ τ)

mutual
  context : D.Context n → E.Context n
  context (D.Context.base Γ) = Old.context Γ
  context (D.Context.extend Γ r A) = E.extend (context Γ) (type A)

  type : D.Type n → E.Shape n
  type (D.Type.base A) = Old.expand A
  type (D.Type.universe r) = Raw.U r
  type (D.Type.product a b A B) = Raw.pi (type A) (type B)
  type (D.Type.decode r t) = term t
  type (D.Type.action Δ A σ) = Raw.replace (E.at (substitution σ)) (type A)

  term : D.Term n → E.Shape n
  term (D.Term.base t) = Old.expand t
  term (D.Term.universe r) = Raw.U r
  term D.Term.newest = Raw.var fzero
  term (D.Term.application a b A B f x) = Raw.app (term f) (term x)
  term (D.Term.action Δ t σ) = Raw.replace (E.at (substitution σ)) (term t)

  substitution : D.Substitution n m → E.Images n m
  substitution (D.Substitution.base σ) = Old.images σ
  substitution (D.Substitution.empty Γ) = E.nil
  substitution {n} (D.Substitution.identity Γ) = tabulate n Raw.var
  substitution (D.Substitution.weakening {n = n} Γ r A) = tabulate n (λ i → Raw.var (fsuc i))
  substitution (D.Substitution.pair r A σ t) = E.cons (term t) (substitution σ)
  substitution (D.Substitution.compose Δ σ τ) = map (E.at (substitution σ)) (substitution τ)
