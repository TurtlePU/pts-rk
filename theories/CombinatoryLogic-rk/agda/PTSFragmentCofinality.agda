{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentCofinality where

-- Uniform conversion from separate scope/node and numerical-field budgets
-- to the actual diagonal fragment grade. The same N bounds the context
-- length and each stored declaration/code node count; d bounds every
-- explicit numerical field and declaration/classifier rank. No payload or
-- output-grade premise is used. This is a code-level resource theorem, not
-- a bound on arbitrary native redexes after expansion.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import CombinatoryCodeHeight using (max-left; max-right; max-least)
open import FiniteBounds using (product-monotone)
import CombinatoryAnnotatedCode as A
import CombinatoryCodePayload as Payload
import CombinatoryCodeLevels as L
import CombinatoryFullMeasure as Full
import CombinatoryNormalContextData as Context
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedSubstitutions as S
import FragmentCodeBounds as Bound
import PTSFragmentMeasure as M
import PTSNormal as P
import PTSFragments as F
import CumulativeRestriction as R
private module Code = A.Syntax A.CatalogueAtom
private variable n m N d r : Nat

code-grade : Nat → Nat → Nat
code-grade N d = Payload.node-bound d N · N

field-grade : Nat → Nat → Nat
field-grade N d = max d (code-grade N d)

diagonal : Nat → Nat → Nat
diagonal N d = N + field-grade N d

CodeBudget : (N d : Nat) → Code.Code n → Set
CodeBudget N d t = (Full.size t ≤ N) × L.Levels d t

code-bound : (t : Code.Code n) → n ≤ N → CodeBudget N d t
  → Payload.size t ≤ code-grade N d
code-bound {N = N} {d = d} t pn (pt , levels) =
  ≤-trans (Payload.size-bound t levels)
    (product-monotone (≤-k+ {k = 32 + 4 · d} pn) pt)

TelescopeBudget : (N d : Nat) → Context.Telescope n → Set
TelescopeBudget N d Context.empty = Unit
TelescopeBudget N d (Context.extend Γ r D) =
  TelescopeBudget N d Γ × ((r ≤ d) × CodeBudget N d D)

private
  telescope-aux : (Γ : Context.Telescope n) → n ≤ N → TelescopeBudget N d Γ
    → Bound.telescope-measure Γ ≤ n + field-grade N d
  telescope-aux Context.empty pn budget = zero-≤
  telescope-aux {n = suc n} {N = N} {d = d} (Context.extend Γ r D) pn (pΓ , pr , pD) =
    suc-≤-suc (max-least (telescope-aux Γ parent pΓ)
      (max-least (≤-trans (≤-trans pr (max-left d (code-grade N d))) ≤SumRight)
        (≤-trans (≤-trans (code-bound D parent pD) (max-right d (code-grade N d))) ≤SumRight)))
    where
    parent : n ≤ N
    parent = ≤-trans ≤-sucℕ pn

telescope-bound : (Γ : Context.Telescope n) → n ≤ N → TelescopeBudget N d Γ
  → Bound.telescope-measure Γ ≤ diagonal N d
telescope-bound Γ pn budget = ≤-trans (telescope-aux Γ pn budget) (≤-+-≤ pn ≤-refl)

images-bound : (σ : Fin m → Code.Code n) → n ≤ N → (∀ i → CodeBudget N d (σ i))
  → M.images σ ≤ code-grade N d
images-bound {m = zero} σ pn budget = zero-≤
images-bound {m = suc m} σ pn budget = max-least
  (code-bound (σ fzero) pn (budget fzero))
  (images-bound (λ i → σ (fsuc i)) pn (λ i → budget (fsuc i)))

ContextBudget : (N d : Nat) → P.Con → Set
ContextBudget N d Γ = (P.length Γ ≤ N) × TelescopeBudget N d (G.Con.telescope (snd Γ))

TypeBudget : (N d : Nat) {Γ : P.Con} → P.Ty Γ r → Set
TypeBudget {r = r} N d T = (r ≤ d) × CodeBudget N d (G.Ty.code T)

TermBudget : (N d : Nat) {Γ : P.Con} {T : P.Ty Γ r} → P.TmAt Γ T → Set
TermBudget N d t = CodeBudget N d (G.Tm.code t)

ValueBudget : (N d : Nat) {Γ : P.Con} → P.Tm Γ → Set
ValueBudget N d t = TypeBudget N d (G.Value.type t) × TermBudget N d (G.Value.term t)

SubBudget : (N d : Nat) {Γ Δ : P.Con} → P.Sub Γ Δ → Set
SubBudget N d σ = ∀ i → CodeBudget N d (S.Sub.images σ i)

context-bound : (Γ : P.Con) → ContextBudget N d Γ → M.context Γ ≤ diagonal N d
context-bound Γ (pn , budget) = telescope-bound (G.Con.telescope (snd Γ)) pn budget

type-bound : {Γ : P.Con} (T : P.Ty Γ r) → P.length Γ ≤ N → TypeBudget N d T
  → M.type T ≤ diagonal N d
type-bound {N = N} {d = d} T pn (pr , budget) = ≤-trans
  (max-least (≤-trans pr (max-left d (code-grade N d)))
    (≤-trans (code-bound (G.Ty.code T) pn budget) (max-right d (code-grade N d)))) ≤SumRight

term-bound : {Γ : P.Con} {T : P.Ty Γ r} (t : P.TmAt Γ T)
  → P.length Γ ≤ N → TermBudget N d t → M.term t ≤ diagonal N d
term-bound {N = N} {d = d} t pn budget = ≤-trans
  (≤-trans (code-bound (G.Tm.code t) pn budget) (max-right d (code-grade N d))) ≤SumRight

value-bound : {Γ : P.Con} (t : P.Tm Γ) → P.length Γ ≤ N → ValueBudget N d t
  → M.value t ≤ diagonal N d
value-bound t pn (pT , pt) = max-least (type-bound (G.Value.type t) pn pT)
  (term-bound (G.Value.term t) pn pt)

substitution-bound : {Γ Δ : P.Con} (σ : P.Sub Γ Δ)
  → P.length Γ ≤ N → SubBudget N d σ → M.substitution σ ≤ diagonal N d
substitution-bound {N = N} {d = d} σ pn budget = ≤-trans
  (≤-trans (images-bound (S.Sub.images σ) pn budget) (max-right d (code-grade N d))) ≤SumRight

-- These are the actual intrinsic carriers; all readback equations are refl.
context : (Γ : P.Con) → ContextBudget N d Γ → F.Con (diagonal N d)
context Γ budget = R.bounded Γ (context-bound Γ budget)

type : (Γ : P.Con) (pΓ : ContextBudget N d Γ) (T : P.Ty Γ r)
  → TypeBudget N d T → F.Ty (context Γ pΓ) r
type Γ pΓ T budget = R.bounded T (type-bound T (fst pΓ) budget)

term : (Γ : P.Con) (pΓ : ContextBudget N d Γ) (T : P.Ty Γ r)
  (pT : TypeBudget N d T) (t : P.TmAt Γ T) → TermBudget N d t
  → F.TmAt (context Γ pΓ) (type Γ pΓ T pT)
term Γ pΓ T pT t budget = R.bounded t (term-bound t (fst pΓ) budget)

value : (Γ : P.Con) (pΓ : ContextBudget N d Γ) (t : P.Tm Γ)
  → ValueBudget N d t → F.Tm (context Γ pΓ)
value Γ pΓ t budget = R.bounded t (value-bound t (fst pΓ) budget)

substitution : (Γ Δ : P.Con) (pΓ : ContextBudget N d Γ) (pΔ : ContextBudget N d Δ)
  (σ : P.Sub Γ Δ) → SubBudget N d σ → F.Sub (context Γ pΓ) (context Δ pΔ)
substitution Γ Δ pΓ pΔ σ budget = R.bounded σ (substitution-bound σ (fst pΓ) budget)
