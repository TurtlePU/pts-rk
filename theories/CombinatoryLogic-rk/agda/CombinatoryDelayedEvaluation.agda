{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedEvaluation where

-- Evaluation of the explicit operation DATA into the previous finite
-- carriers. All recursion is on actual syntax children. The environment
-- parameter is an already evaluated context, so Pi can extend it without
-- recursively processing a synthesized delayed context.
-- No typing derivation, native term, checker or normalization is consulted.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryCanonicalAtoms as Programs
import CombinatoryAnnotatedOpening as Opening
import CombinatoryIntrinsicCertificates as Old
import CombinatoryDelayedSyntax as D
private module Code = A.Syntax A.CatalogueAtom
private variable n m l : Nat

declarations : Old.Context n → Bracket.Context n
declarations Old.empty = Programs.empty
declarations (Old.extend Γ a A) = Programs.extend (declarations Γ) a A

tabulate : (m : Nat) → (Fin m → Code.Code n) → Old.Images n m
tabulate zero f = Old.nil
tabulate (suc m) f = Old.cons (f fzero) (tabulate m (λ i → f (fsuc i)))

map : (Fin m → Code.Code n) → Old.Images m l → Old.Images n l
map σ Old.nil = Old.nil
map σ (Old.cons t τ) = Old.cons (Opening.replace σ t) (map σ τ)

mutual
  context : D.Context n → Old.Context n
  context (D.Context.base Γ) = Γ
  context (D.Context.extend Γ a A) = Old.extend (context Γ) a (type (context Γ) A)

  type : Old.Context n → D.Type n → Code.Code n
  type Γ (D.Type.base A) = A
  type Γ (D.Type.universe r) = Code.universe r
  type Γ (D.Type.product a b A B) =
    let D = type Γ A
        E = type (Old.extend Γ a D) B
    in Programs.product (declarations Γ) a b D E
  type Γ (D.Type.decode r t) = term Γ t
  type Γ (D.Type.action Δ A σ) =
    Opening.replace (Old.at (substitution Γ σ)) (type (context Δ) A)

  term : Old.Context n → D.Term n → Code.Code n
  term Γ (D.Term.base t) = t
  term Γ (D.Term.universe r) = Code.universe r
  term Γ D.Term.newest = Code.var fzero
  term Γ (D.Term.application a b A B f x) =
    let D = type Γ A
        E = type (Old.extend Γ a D) B
    in Code.application a b D (Bracket.compile-fixed (declarations Γ) a D E)
      (term Γ f) (term Γ x)
  term Γ (D.Term.action Δ t σ) =
    Opening.replace (Old.at (substitution Γ σ)) (term (context Δ) t)

  substitution : Old.Context n → D.Substitution n m → Old.Images n m
  substitution Γ (D.Substitution.base σ) = σ
  substitution Γ (D.Substitution.empty Δ) = Old.nil
  substitution {n} Γ (D.Substitution.identity Δ) = tabulate n Code.var
  substitution Γ (D.Substitution.weakening {n = n} Δ a A) = tabulate n (λ i → Code.var (fsuc i))
  substitution Γ (D.Substitution.pair a A σ t) = Old.cons (term Γ t) (substitution Γ σ)
  substitution Γ (D.Substitution.compose Δ σ τ) =
    map (Old.at (substitution Γ σ)) (substitution (context Δ) τ)

-- All public evaluators retain the exact old computational carriers.
type-in : (Γ : D.Context n) → D.Type n → Code.Code n
type-in Γ = type (context Γ)
term-in : (Γ : D.Context n) → D.Term n → Code.Code n
term-in Γ = term (context Γ)
substitution-in : (Γ : D.Context n) → D.Substitution n m → Old.Images n m
substitution-in Γ = substitution (context Γ)
