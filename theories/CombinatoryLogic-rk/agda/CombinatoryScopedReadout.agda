{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryScopedReadout where

-- Scope/context and variable reconstruction for the actual context-relative
-- graph interface. Only its type/term maps and point computations are
-- parameters; no raw-source typing or variable-representation result is.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl; ~_)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as Stages
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import NominalOperations as N
import NominalStructure as Nominal
import NominalOriginalReadout as Original
import NormalizedNaturalModel as M
import NativeTyping as Native
import NativeInversion as Inversion
import CombinatoryRealizationRawSoundness as Sound
import BoundedReduction as Raw
private module S = Annotated.CatalogueSource

private
  cast-term : {m n : Nat} → m ≡ n → Native.Term m → Native.Term n
  cast-term p = subst Native.Term p
  cast-context : {m n : Nat} → m ≡ n → Native.Context m → Native.Context n
  cast-context p = subst Native.Context p

  cast-typed : {m n : Nat} (p : m ≡ n) {Γ : Native.Context m} {t A : Native.Term m}
    → Native.Typ Γ t A → Native.Typ (cast-context p Γ) (cast-term p t) (cast-term p A)
  cast-typed {m} p = J (λ n p → {Γ : Native.Context m} {t A : Native.Term m}
    → Native.Typ Γ t A → Native.Typ (cast-context p Γ) (cast-term p t) (cast-term p A))
    (λ h → transport-typing h) p
    where
    transport-typing : {Γ : Native.Context m} {t A : Native.Term m}
      → Native.Typ Γ t A → Native.Typ (cast-context refl Γ) (cast-term refl t) (cast-term refl A)
    transport-typing {Γ} {t} {A} h = subst (λ z → Native.Typ (fst z) (fst (snd z)) (snd (snd z)))
      (λ i → substRefl {B = Native.Context} Γ (~ i) ,
        substRefl {B = Native.Term} t (~ i) , substRefl {B = Native.Term} A (~ i)) h

  cast-wf : {m n : Nat} (p : m ≡ n) {Γ : Native.Context m}
    → Native.WellFormed Γ → Native.WellFormed (cast-context p Γ)
  cast-wf {m} p = J (λ n p → {Γ : Native.Context m}
    → Native.WellFormed Γ → Native.WellFormed (cast-context p Γ))
    (λ {Γ} h → subst Native.WellFormed (sym (substRefl {B = Native.Context} Γ)) h) p

  cast-universe : {m n : Nat} (p : m ≡ n) (r : Nat) → cast-term p (Raw.U r) ≡ Raw.U r
  cast-universe {m} p r = J (λ n p → cast-term p (Raw.U r) ≡ Raw.U r) (substRefl {B = Native.Term} {x = m} (Raw.U r)) p
  cast-fresh : {m n : Nat} (p : m ≡ n)
    → cast-term (cong suc p) (Raw.var fzero) ≡ Raw.var fzero
  cast-fresh {m} p = J (λ n p → cast-term (cong suc p) (Raw.var fzero) ≡ Raw.var fzero) (substRefl {B = Native.Term} {x = suc m} (Raw.var fzero)) p
  cast-shift : {m n : Nat} (p : m ≡ n) (t : Native.Term m)
    → cast-term (cong suc p) (Raw.shift t) ≡ Raw.shift (cast-term p t)
  cast-shift {m} p t = J (λ n p → cast-term (cong suc p) (Raw.shift t) ≡ Raw.shift (cast-term p t))
    (substRefl {B = Native.Term} {x = suc m} (Raw.shift t)
      ∙ cong Raw.shift (sym (substRefl {B = Native.Term} {x = m} t))) p

  cast-beta : {m n : Nat} (p : m ≡ n) {t u : Native.Term m}
    → Native.Beta t u → Native.Beta (cast-term p t) (cast-term p u)
  cast-beta {m} p = J (λ n p → {t u : Native.Term m}
    → Native.Beta t u → Native.Beta (cast-term p t) (cast-term p u))
    (λ {t} {u} h → subst (λ z → Native.Beta (fst z) (snd z))
      (λ i → substRefl {B = Native.Term} t (~ i) , substRefl {B = Native.Term} u (~ i)) h) p

  cast-app : {m n : Nat} (p : m ≡ n) (f x : Native.Term m)
    → cast-term p (Raw.app f x) ≡ Raw.app (cast-term p f) (cast-term p x)
  cast-app {m} p f x = J (λ n p → cast-term p (Raw.app f x) ≡ Raw.app (cast-term p f) (cast-term p x))
    (substRefl {B = Native.Term} {x = m} (Raw.app f x)
      ∙ cong₂ Raw.app (sym (substRefl {B = Native.Term} {x = m} f))
        (sym (substRefl {B = Native.Term} {x = m} x))) p

  cast-pi : {m n : Nat} (p : m ≡ n) (D : Native.Term m) (E : Native.Term (suc m))
    → cast-term p (Raw.pi D E) ≡ Raw.pi (cast-term p D) (cast-term (cong suc p) E)
  cast-pi {m} p D E = J (λ n p → cast-term p (Raw.pi D E) ≡ Raw.pi (cast-term p D) (cast-term (cong suc p) E))
    (substRefl {B = Native.Term} {x = m} (Raw.pi D E)
      ∙ cong₂ Raw.pi (sym (substRefl {B = Native.Term} {x = m} D))
        (sym (substRefl {B = Native.Term} {x = suc m} E))) p

  cast-opened : {m n : Nat} (p : m ≡ n) (E : Native.Term m)
    → cast-term (cong suc p) (Raw.app (Raw.shift E) (Raw.var fzero))
      ≡ Raw.app (Raw.shift (cast-term p E)) (Raw.var fzero)
  cast-opened p E = cast-app (cong suc p) (Raw.shift E) (Raw.var fzero)
    ∙ cong₂ Raw.app (cast-shift p E) (cast-fresh p)

-- Reindex the actual ordinary native application certificate as a whole.
-- This is the final scope bookkeeping needed by Readout.application.
cast-meaning : {m n a b : Nat} (p : m ≡ n) {Γ : Native.Context m} {D E f x out : Native.Term m}
  → Sound.ApplicationMeaning Γ a b D E f x out
  → Sound.ApplicationMeaning (cast-context p Γ) a b
      (cast-term p D) (cast-term p E) (cast-term p f) (cast-term p x) (cast-term p out)
cast-meaning {a = a} {b} p {Γ} {D} {E} {f} {x} {out} meaning = record
  { domain = subst (Native.Typ (cast-context p Γ) (cast-term p D)) (cast-universe p a)
      (cast-typed p Given.domain)
  ; family = subst (Native.Typ (cast-context p Γ) (cast-term p E))
      (cast-pi p D (Raw.U b) ∙ cong (Raw.pi (cast-term p D)) (cast-universe (cong suc p) b))
      (cast-typed p Given.family)
  ; function = subst (Native.Typ (cast-context p Γ) (cast-term p f))
      (cast-pi p D (Raw.app (Raw.shift E) (Raw.var fzero))
        ∙ cong (Raw.pi (cast-term p D)) (cast-opened p E)) (cast-typed p Given.function)
  ; argument = cast-typed p Given.argument
  ; computes = Native.beta-trans (Inversion.beta-path (sym (cast-app p f x))) (cast-beta p Given.computes)
  }
  where module Given = Sound.ApplicationMeaning meaning

-- This is precisely the context fragment of the graph under construction:
-- extend-graph is obtained from its extend-env and snd(totalTy ...).
module Contexts
  (Graph : C.Con → N.Con → Set)
  (interpret-type : ∀ {Γ r} (γ : N.Con) → Graph Γ γ → C.Ty Γ r → N.Ty γ r)
  (empty-graph : Graph C.empty N.ε)
  (extend-graph : ∀ {Γ r} (γ : N.Con) (w : Graph Γ γ) (A : C.Ty Γ r)
    → Graph (C.ext Γ A) (N.ext γ (interpret-type γ w A))) where

  Env : C.Con → Set
  Env Γ = Σ N.Con (Graph Γ)

  environment : ∀ {n} (Ω : S.Context n) → Env (S.world Ω)
  environment S.empty = N.ε , empty-graph
  environment (S.extend Ω r D v represented sorted) =
    N.ext γ (interpret-type γ w (C.El r v sorted)) , extend-graph γ w (C.El r v sorted)
    where
    γ = fst (environment Ω)
    w = snd (environment Ω)

  scope : ∀ {n} (Ω : S.Context n) → M.length (N.rawCon (fst (environment Ω))) ≡ n
  scope S.empty = refl
  scope (S.extend Ω r D v represented sorted) = cong suc (scope Ω)

  context : ∀ {n} (Ω : S.Context n) → Native.Context n
  context Ω = cast-context (scope Ω) (M.context (N.rawCon (fst (environment Ω))))

  wellformed : ∀ {n} (Ω : S.Context n) → Native.WellFormed (context Ω)
  wellformed Ω = cast-wf (scope Ω) (M.wellformed (N.rawCon (fst (environment Ω))))

  type : ∀ {n r} (Ω : S.Context n) → C.Ty (S.world Ω) r → Native.Term n
  type Ω A = cast-term (scope Ω) (Nominal.code (interpret-type (fst (environment Ω)) (snd (environment Ω)) A))

  sorted : ∀ {n r} (Ω : S.Context n) (A : C.Ty (S.world Ω) r)
    → Native.Typ (context Ω) (type Ω A) (Raw.U r)
  sorted {r = r} Ω A = subst (Native.Typ (context Ω) (type Ω A)) (cast-universe (scope Ω) r)
    (cast-typed (scope Ω) (Original.sorted (interpret-type (fst (environment Ω)) (snd (environment Ω)) A)))

  module Terms
    (interpret-term : ∀ {Γ} (γ : N.Con) → Graph Γ γ → C.Tm Γ → N.Tm γ)
    (fresh : ∀ {Γ r} (γ : N.Con) (w : Graph Γ γ) (A : C.Ty Γ r)
      → Nominal.body (interpret-term (N.ext γ (interpret-type γ w A)) (extend-graph γ w A) (C.q A))
        ≡ Raw.var fzero)
    (weaken : ∀ {Γ r} (γ : N.Con) (w : Graph Γ γ) (A : C.Ty Γ r) (t : C.Tm Γ)
      → Nominal.body (interpret-term (N.ext γ (interpret-type γ w A)) (extend-graph γ w A) (C.subTm t (C.wk A)))
        ≡ Raw.shift (Nominal.body (interpret-term γ w t))) where

    subject : ∀ {n} (Ω : S.Context n) → C.Tm (S.world Ω) → Native.Term n
    subject Ω t = cast-term (scope Ω) (Nominal.body (interpret-term (fst (environment Ω)) (snd (environment Ω)) t))

    classifier : ∀ {n} (Ω : S.Context n) → C.Tm (S.world Ω) → Native.Term n
    classifier Ω t = cast-term (scope Ω) (Nominal.code (snd
      (N.tyOf (interpret-term (fst (environment Ω)) (snd (environment Ω)) t))))

    typed : ∀ {n} (Ω : S.Context n) (t : C.Tm (S.world Ω))
      → Native.Typ (context Ω) (subject Ω t) (classifier Ω t)
    typed Ω t = cast-typed (scope Ω)
      (Original.typed (interpret-term (fst (environment Ω)) (snd (environment Ω)) t))

    guarded : ∀ {n r} (Ω : S.Context n) (t : C.Tm (S.world Ω)) (A : C.Ty (S.world Ω) r)
      → N.tyOf (interpret-term (fst (environment Ω)) (snd (environment Ω)) t)
        ≡ (r , interpret-type (fst (environment Ω)) (snd (environment Ω)) A)
      → Native.Typ (context Ω) (subject Ω t) (type Ω A)
    guarded Ω t A p = cast-typed (scope Ω) (Original.at
      (interpret-term (fst (environment Ω)) (snd (environment Ω)) t)
      (interpret-type (fst (environment Ω)) (snd (environment Ω)) A) p)

    universe-typing : ∀ {n} (Ω : S.Context n) (r : Nat) (D : C.Tm (S.world Ω))
      → N.tyOf (interpret-term (fst (environment Ω)) (snd (environment Ω)) D)
          ≡ (zero , interpret-type (fst (environment Ω)) (snd (environment Ω)) (C.U r))
      → Nominal.code (interpret-type (fst (environment Ω)) (snd (environment Ω)) (C.U r)) ≡ Raw.U r
      → Native.Typ (context Ω) (subject Ω D) (Raw.U r)
    universe-typing Ω r D p code = subst (Native.Typ (context Ω) (subject Ω D))
      (cong (cast-term (scope Ω)) code ∙ cast-universe (scope Ω) r) (guarded Ω D (C.U r) p)

    decoded-typing : ∀ {n} (Ω : S.Context n) (r : Nat) (D t : C.Tm (S.world Ω))
      (pD : C.tyOf D ≡ (zero , C.U r))
      → N.tyOf (interpret-term (fst (environment Ω)) (snd (environment Ω)) t)
          ≡ (r , interpret-type (fst (environment Ω)) (snd (environment Ω)) (C.El r D pD))
      → Nominal.code (interpret-type (fst (environment Ω)) (snd (environment Ω)) (C.El r D pD))
          ≡ Nominal.body (interpret-term (fst (environment Ω)) (snd (environment Ω)) D)
      → Native.Typ (context Ω) (subject Ω t) (subject Ω D)
    decoded-typing Ω r D t pD p code = subst (Native.Typ (context Ω) (subject Ω t))
      (cong (cast-term (scope Ω)) code) (guarded Ω t (C.El r D pD) p)

    variable-code : ∀ {n} (Ω : S.Context n) (i : Fin n)
      → subject Ω (S.environment Ω i) ≡ Raw.var i
    variable-code S.empty ()
    variable-code (S.extend Ω r D v represented sorted) i = Stages.fin-cases
      (λ i → subject (S.extend Ω r D v represented sorted) (S.environment (S.extend Ω r D v represented sorted) i) ≡ Raw.var i)
      i here there
      where
      γ = fst (environment Ω)
      w = snd (environment Ω)
      A = C.El r v sorted
      here : subject (S.extend Ω r D v represented sorted) (C.q A) ≡ Raw.var fzero
      here = cong (cast-term (cong suc (scope Ω))) (fresh γ w A) ∙ cast-fresh (scope Ω)
      there : (j : Fin _) → subject (S.extend Ω r D v represented sorted)
        (C.subTm (S.environment Ω j) (C.wk A)) ≡ Raw.var (fsuc j)
      there j = cong (cast-term (cong suc (scope Ω))) (weaken γ w A (S.environment Ω j))
        ∙ cast-shift (scope Ω) (Nominal.body (interpret-term γ w (S.environment Ω j)))
        ∙ cong Raw.shift (variable-code Ω j)
