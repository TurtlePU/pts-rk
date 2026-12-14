{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchTyping where

-- ORIGINAL typing for the Church input, before combinator compilation.
-- This mirrors ChurchSTLC.typing_preserved/closed_typing and deliberately
-- does not reverse the forward beta theorem to type the compiled expansion.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BinderFreeCore using (Ty; ι; _⇒_)
open import Cubical.Data.Unit using (tt)
import SKSource as L
import CombinatoryChurchEncoding as C
open import CombinatoryChurchEncodingSound using (code; code-rename; erase; close)
import BoundedReduction as R
import NativeTyping as N
open import NativeSubstitution using (weakening)
private variable n m : Nat

code-replace : (σ : Fin n → N.Term m) (D : Ty) (o : Fin n) (p : Fin m)
  → σ o ≡ R.var p → R.replace σ (code D o) ≡ code D p
code-replace σ ι o p eq = eq
code-replace σ (D ⇒ E) o p eq = cong₂ R.pi (code-replace σ D o p eq)
  (code-replace (R.liftSubstitution σ) E (fsuc o) (fsuc p) (cong R.shift eq))

code-substitute : (D : Ty) (o : Fin n) (x : N.Term n)
  → R.substitute (code D (fsuc o)) x ≡ code D o
code-substitute D o x = code-replace (R.single x) D (fsuc o) o refl

code-normal : (D : Ty) (o : Fin n) → R.Normal (code D o)
code-normal ι o = tt
code-normal (D ⇒ E) o = code-normal D o , code-normal E (fsuc o)

code-sorted : {Γ : N.Context n} (D : Ty) (o : Fin n)
  → N.Typ Γ (R.var o) (R.U zero) → N.Typ Γ (code D o) (R.U (C.order D))
code-sorted ι o h = h
code-sorted (D ⇒ E) o h = N.product (code-sorted D o h)
  (code-sorted E (fsuc o) (weakening h))

context : (Γ : L.Con) → N.Context (suc (L.length Γ))
context L.ε = N.extend N.empty (R.U zero)
context (Γ L.▻ D) = N.extend (context Γ) (code D (C.ground-index Γ))

ground-typed : (Γ : L.Con) → N.Typ (context Γ) (R.var (C.ground-index Γ)) (R.U zero)
ground-typed L.ε = N.lookup-var fzero
ground-typed (Γ L.▻ D) = weakening (ground-typed Γ)

context-wf : (Γ : L.Con) → N.WellFormed (context Γ)
context-wf L.ε = N.wf-extend N.wf-empty (N.universe zero)
context-wf (Γ L.▻ D) = N.wf-extend (context-wf Γ)
  (code-sorted D (C.ground-index Γ) (ground-typed Γ))

variable-typed : ∀ {Γ D} (i : L.Var Γ D)
  → N.Typ (context Γ) (R.var (C.slot i)) (code D (C.ground-index Γ))
variable-typed (L.vz {Γ} {A = D}) = subst (N.Typ _ (R.var fzero))
  (code-rename fsuc D (C.ground-index Γ)) (N.lookup-var fzero)
variable-typed (L.vs {Γ} {A = D} i) = subst (N.Typ _ (R.var (fsuc (C.slot i))))
  (code-rename fsuc D (C.ground-index Γ)) (weakening (variable-typed i))

typed : ∀ {Γ D} {t : L.Source Γ D} → C.Pure t
  → N.Typ (context Γ) (erase t) (code D (C.ground-index Γ))
typed (C.pure-var i) = variable-typed i
typed {Γ} (C.pure-lam {D = D} pb) = N.abstraction
  (code-sorted D (C.ground-index Γ) (ground-typed Γ)) (typed pb)
typed {Γ} (C.pure-app {E = E} {f = f} {x = x} pf px) =
  subst (N.Typ _ (R.app (erase f) (erase x))) (code-substitute E (C.ground-index Γ) (erase x))
    (N.application (typed pf) (typed px))

closed-typed : ∀ {D} {t : L.Source L.ε D} → C.Pure t
  → N.Typ N.empty (close t) (R.pi (R.U zero) (code D fzero))
closed-typed p = N.abstraction (N.universe zero) (typed p)
