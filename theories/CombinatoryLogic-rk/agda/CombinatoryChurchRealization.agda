{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchRealization where

-- Exact source realization of the Church encoder. The source derivations
-- validate the already specified pure programs; they do not run an evaluator.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J)
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BinderFreeCore using (Ty; ι; _⇒_)
import SKSource as L
import CatalogueStages as St
import StrongCombinatory as C
import AnnotatedCombinatorySource as Annotated
import CombinatoryRealizedAlgebra as R
import CombinatoryRealizedArrow as Arrow
import CombinatoryRealizationNaturality as Natural
import CombinatoryDeclarationRealization as Declaration
import CombinatoryChurchEncoding as Encode
import CombinatoryChurchRenaming as Rename
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryBracketCorrectness as Bracket
private module S = Annotated.CatalogueSource

simple-type : ∀ {n} {Ω : S.Context n} {o : Fin n}
  → R.Type Ω zero (S.var o) → (D : Ty) → R.Type Ω (Encode.order D) (Encode.simple D o)
simple-type O ι = O
simple-type O (D ⇒ E) = Arrow.Arrow.type (simple-type O D) (simple-type O E)

module Weaken {n a b} {Ω : S.Context n} {D E : S.Code n}
  (A : R.Type Ω a D) (B : R.Type Ω b E) where
  private domain = R.decode A
  type : R.Type (R.extend A) b (S.rename fsuc E)
  type = R.type (C.subTm (R.Type.value B) (C.wk domain))
    (Natural.Catalogue.weaken-realizes Ω a D (R.Type.value A)
      (R.Type.realizes A) (R.Type.sorted A) (R.Type.realizes B))
    (C.El-sub-guard b (R.Type.value B) (R.Type.sorted B) (C.wk domain))
  decoded : R.decode type ≡ C.subTy (R.decode B) (C.wk domain)
  decoded = sym (C.El-sub b (R.Type.value B) (R.Type.sorted B) (C.wk domain) (R.Type.sorted type))

record World (Γ : L.Con) : Set where
  constructor world
  field
    context : S.Context (suc (L.length Γ))
    ground : R.Type context zero (S.var (Encode.ground-index Γ))

initial : World L.ε
initial = world Ω (R.type (S.environment Ω fzero) (S.variable-code fzero) sorted)
  where
  U : R.Type S.empty zero (S.universe zero)
  U = R.universe zero
  Ω : S.Context 1
  Ω = R.extend U
  sorted : C.tyOf (S.environment Ω fzero) ≡ (zero , C.U zero)
  sorted = (λ i → zero , C.subTy (C.El-univ zero i) (C.wk (R.decode U)))
    ∙ λ i → zero , C.U-sub zero (C.wk (R.decode U)) i

world-of : (Γ : L.Con) → World Γ
world-of L.ε = initial
world-of (Γ L.▻ D) = world (R.extend A) (Weaken.type A O)
  where
  O = World.ground (world-of Γ)
  A = simple-type O D

context : (Γ : L.Con) → S.Context (suc (L.length Γ))
context Γ = World.context (world-of Γ)
ground : (Γ : L.Con) → R.Type (context Γ) zero (S.var (Encode.ground-index Γ))
ground Γ = World.ground (world-of Γ)
type : (Γ : L.Con) (D : Ty) → R.Type (context Γ) (Encode.order D) (Encode.simple D (Encode.ground-index Γ))
type Γ D = simple-type (ground Γ) D

declarations : (Γ : L.Con) → S.declaration (context Γ) ≡ Encode.declarations Γ
declarations L.ε = funExt λ i → St.fin-cases
  (λ i → S.declaration (context L.ε) i ≡ Encode.declarations L.ε i) i refl (λ ())
declarations (Γ L.▻ D) = funExt λ i → St.fin-cases
  (λ i → S.declaration (context (Γ L.▻ D)) i ≡ Encode.declarations (Γ L.▻ D) i)
  i refl (λ j → cong (λ q → fst q , S.rename fsuc (snd q)) (cong (λ f → f j) (declarations Γ)))

slot-declaration : ∀ {Γ D} (i : L.Var Γ D)
  → Encode.declarations Γ (Encode.slot i)
    ≡ (Encode.order D , Encode.simple D (Encode.ground-index Γ))
slot-declaration (L.vz {Γ} {A = D}) = λ i → Encode.order D , Rename.simple fsuc D (Encode.ground-index Γ) i
slot-declaration (L.vs {Γ} {A = D} j) =
  cong (λ q → fst q , S.rename fsuc (snd q)) (slot-declaration j)
    ∙ λ i → Encode.order D , Rename.simple fsuc D (Encode.ground-index Γ) i

private
  variable-at : ∀ {n} (Ω : S.Context n) (i : Fin n)
    (rc : Σ Nat (λ _ → S.Code n)) → S.declaration Ω i ≡ rc
    → (A : R.Type Ω (fst rc) (snd rc)) → R.Term A (S.var i)
  variable-at Ω i rc path = J (λ rc _ → (A : R.Type Ω (fst rc) (snd rc)) → R.Term A (S.var i)) here path
    where
    module D = Declaration.Catalogue
    p = D.classify Ω i
    r = fst (S.declaration Ω i)
    classifier : R.Type Ω r (snd (S.declaration Ω i))
    classifier = R.type (D.value p) (D.realizes p) (D.sorted p)
    here : (A : R.Type Ω r (snd (S.declaration Ω i))) → R.Term A (S.var i)
    here A = R.term (S.environment Ω i) (S.variable-code i)
      (D.classifies p ∙ λ j → r , R.type-equal classifier A refl j)

variable-term : ∀ {Γ D} (i : L.Var Γ D) → R.Term (type Γ D) (S.var (Encode.slot i))
variable-term {Γ} {D} i = variable-at (context Γ) (Encode.slot i)
  (Encode.order D , Encode.simple D (Encode.ground-index Γ))
  (cong (λ δ → δ (Encode.slot i)) (declarations Γ) ∙ slot-declaration i) (type Γ D)

weakened-type : (Γ : L.Con) (D E : Ty)
  → R.decode (type (Γ L.▻ D) E) ≡ C.subTy (R.decode (type Γ E)) (C.wk (R.decode (type Γ D)))
weakened-type Γ D E = R.type-equal (type (Γ L.▻ D) E) (Weaken.type (type Γ D) (type Γ E))
    (sym (Rename.simple fsuc E (Encode.ground-index Γ)))
  ∙ Weaken.decoded (type Γ D) (type Γ E)

private
  abstract
    recode : ∀ {n r} {Ω : S.Context n} {D s t : S.Code n} {A : R.Type Ω r D}
      → s ≡ t → R.Term A s → R.Term A t
    recode {Ω = Ω} p v = R.term (R.Term.value v)
      (subst (λ code → S.Realizes Ω code (R.Term.value v)) p (R.Term.realizes v)) (R.Term.typed v)

module Lambda (Γ : L.Con) (D E : Ty) (t : S.Code (suc (suc (L.length Γ))))
  (body : R.Term (type (Γ L.▻ D) E) t) where
  private
    module Function = Arrow.Arrow.Function (type Γ D) (type Γ E) {t = t}
      (R.Term.value body) (R.Term.realizes body)
      (R.Term.typed body ∙ λ i → Encode.order E , weakened-type Γ D E i)
  abstract
    term : R.Term {n = suc (L.length Γ)} {r = Encode.order (D ⇒ E)}
      {Ω = context Γ} {code = Encode.simple (D ⇒ E) (Encode.ground-index Γ)} (type Γ (D ⇒ E))
      (Compiler.compile-fixed (Encode.declarations Γ) (Encode.order D)
        (Encode.simple D (Encode.ground-index Γ)) t)
    term = R.convert {A = Arrow.Arrow.type (type Γ D) (type Γ E)}
      (type Γ (D ⇒ E)) refl (recode {n = suc (L.length Γ)} {r = Encode.order (D ⇒ E)}
      {Ω = context Γ} {D = Encode.simple (D ⇒ E) (Encode.ground-index Γ)}
      {s = Compiler.compile-fixed (S.declaration (context Γ)) (Encode.order D)
        (Encode.simple D (Encode.ground-index Γ)) t}
      {t = Compiler.compile-fixed (Encode.declarations Γ) (Encode.order D)
        (Encode.simple D (Encode.ground-index Γ)) t}
      {A = Arrow.Arrow.type (type Γ D) (type Γ E)}
      (cong (λ δ → Compiler.compile-fixed δ (Encode.order D)
        (Encode.simple D (Encode.ground-index Γ)) t) (declarations Γ)) Function.term)

module Application (Γ : L.Con) (D E : Ty) (f x : S.Code (suc (L.length Γ)))
  (function : R.Term (type Γ (D ⇒ E)) f) (argument : R.Term (type Γ D) x) where
  abstract
    term : R.Term (type Γ E) (S.application (Encode.order D) (Encode.order E)
      (Encode.simple D (Encode.ground-index Γ)) (Encode.family D E (Encode.ground-index Γ)) f x)
    term = Arrow.Arrow.Apply.term (type Γ D) (type Γ E) {f = f} {x = x}
      (R.convert {A = type Γ (D ⇒ E)} (Arrow.Arrow.type (type Γ D) (type Γ E)) refl function) argument

abstract
  realize : ∀ {Γ D} {t : L.Source Γ D} → Encode.Pure t → R.Term (type Γ D) (Encode.encode t)
  realize {Γ} {D} (Encode.pure-var i) = variable-term {Γ = Γ} {D = D} i
  realize {Γ} (Encode.pure-lam {D = D} {E = E} {b = body} pb) =
    Lambda.term Γ D E (Encode.encode body) (realize {Γ = Γ L.▻ D} {D = E} {t = body} pb)
  realize {Γ} (Encode.pure-app {D = D} {E = E} {f = f} {x = x} pf px) =
    Application.term Γ D E (Encode.encode f) (Encode.encode x)
      (realize {Γ = Γ} {D = D ⇒ E} {t = f} pf) (realize {Γ = Γ} {D = D} {t = x} px)

private
  empty-context : S.declaration S.empty ≡ Atoms.empty
  empty-context = funExt λ ()
  abstract
    recode-type : ∀ {n r} {Ω : S.Context n} {D E : S.Code n}
      → D ≡ E → R.Type Ω r D → R.Type Ω r E
    recode-type {Ω = Ω} p A = R.type (R.Type.value A)
      (subst (λ code → S.Realizes Ω code (R.Type.value A)) p (R.Type.realizes A)) (R.Type.sorted A)

module Closed (D : Ty) where
  private
    U : R.Type S.empty zero (S.universe zero)
    U = R.universe zero
    B = type L.ε D
    code-path : Atoms.product (S.declaration S.empty) zero (Encode.order D)
      (S.universe zero) (Encode.simple D fzero)
      ≡ Atoms.product Atoms.empty zero (Encode.order D) (S.universe zero) (Encode.simple D fzero)
    code-path = cong (λ δ → Atoms.product δ zero (Encode.order D)
      (S.universe zero) (Encode.simple D fzero)) empty-context
  abstract
    classifier : R.Type S.empty (max 1 (Encode.order D))
      (Atoms.product Atoms.empty zero (Encode.order D) (S.universe zero) (Encode.simple D fzero))
    classifier = recode-type code-path (R.Product.product U B)

    function : {t : S.Code 1} → R.Term B t
      → R.Term classifier (Compiler.compile-fixed Atoms.empty zero (S.universe zero) t)
    function {t} body = R.convert {A = R.Product.product U B} classifier code-path
      (recode {A = R.Product.product U B}
        (cong (λ δ → Compiler.compile-fixed δ zero (S.universe zero) t) empty-context)
        (R.Product.function U B {t = t} body))

close-realizes : ∀ {D} {t : L.Source L.ε D} → Encode.Pure t
  → R.Term (Closed.classifier D) (Encode.close t)
close-realizes {D} {t} p = Closed.function D {t = Encode.encode t} (realize {Γ = L.ε} {D = D} {t = t} p)

import SKSourceEquality as SourceView
import CombinatoryChurchSurface as Surface

surface-realizes : ∀ {D} {t : L.Source L.ε D} → Encode.Pure t
  → R.Term (Closed.classifier D) (Surface.close (SourceView.forget t))
surface-realizes {D} {t} p = recode {A = Closed.classifier D}
  (sym (Surface.close-agrees t)) (close-realizes {D = D} {t = t} p)
