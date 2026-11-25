{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchDataPrograms where

-- A fixed first-order data constructor is an actual closed native program.
-- It neither inspects proof histories nor performs recursive self-encoding.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
import ChurchRuleSyntax as Rule
import CatalogueStages as St
import NativeChurchTree as Tree
import NativeChurchPatterns as Pattern
import NativeChurchRuleMethods as M
import NativeChurchConstructorMethods as Closed
import NativeChurchRuleApplication as Apply
import NativeChurchOperationPrograms as Programs
import NativeAlgebra as A
import NativeTyping as N
import BoundedReduction as R
private variable m n v : Nat

program : (r : Nat) → Rule.Pattern v → N.Term n
program {v = v} r p = Closed.abstract-parameters r v (Pattern.compile r (λ i → R.var (M.slot i)) p)
type : (r v : Nat) → N.Term n
type r v = M.quantify r v (Tree.code-type r)
rank : Nat → Nat → Nat
rank r v = M.quantifier-rank r v (Tree.code-rank r)
program-typed : (Γ : N.Context n) (r : Nat) (p : Rule.Pattern v)
  → N.Typ Γ (program r p) (type r v)
program-typed {v = v} Γ r p = Closed.abstract-typed r v
  (Pattern.typed r (λ i → R.var (M.slot i)) (M.slot-typed Γ r v) p)
type-sorted : (Γ : N.Context n) (r v : Nat)
  → N.Typ Γ (type r v) (R.U (rank r v))
type-sorted Γ r v = M.quantify-sorted r v (Tree.code-sorted (M.context r v Γ) r)

fill-slot : (v : Nat) (σ : Fin m → N.Term n) (xs : Fin v → N.Term n) (i : Fin v)
  → Programs.parameter-fill v σ xs (M.slot i) ≡ xs i
fill-slot zero σ xs ()
fill-slot (suc v) σ xs i = St.fin-cases (λ i → Programs.parameter-fill (suc v) σ xs (M.slot i) ≡ xs i) i refl (λ j → fill-slot v σ (λ z → xs (fsuc z)) j)

apply : (r : Nat) → Rule.Pattern v → (Fin v → N.Term n) → N.Term n
apply {v = v} r p xs = Apply.parameters v (program r p) xs
apply-typed : {Γ : N.Context n} (r : Nat) (p : Rule.Pattern v) (xs : Fin v → N.Term n)
  → ((i : Fin v) → N.Typ Γ (xs i) (Tree.code-type r))
  → N.Typ Γ (apply r p xs) (Tree.code-type r)
apply-typed {v = v} {Γ = Γ} r p xs hs = Apply.parameters-typed r v xs (program-typed Γ r p) hs

beta : (r : Nat) (p : Rule.Pattern v) (σ : Fin m → N.Term n) (xs : Fin v → N.Term n)
  → R.Steps (Apply.parameters v (R.replace σ (program r p)) xs) (Pattern.compile r xs p)
beta {v = v} r p σ xs = subst (R.Steps _)
  (Pattern.substitution (Programs.parameter-fill v σ xs) r (λ i → R.var (M.slot i)) p
    ∙ cong (λ ys → Pattern.compile r ys p) (funExt (fill-slot v σ xs)))
  (Programs.parameters-beta r v (Pattern.compile r (λ i → R.var (M.slot i)) p) σ xs)

apply-beta : (r : Nat) (p : Rule.Pattern v) (xs : Fin v → N.Term n)
  → R.Steps (apply r p xs) (Pattern.compile r xs p)
apply-beta {v = v} r p xs = subst (λ f → R.Steps (Apply.parameters v f xs) (Pattern.compile r xs p))
  (A.replace-id (program r p)) (beta r p R.var xs)
