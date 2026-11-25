{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsOperations where

-- The existing normal operations with input-computed output grades.
-- Bounds are irrelevant; erasing every wrapper gives the original operation
-- definitionally. No bounded output is supplied as an input assumption.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat.Order
open import CombinatoryCodeHeight using (max-left; max-right; max-least)
import PTSNormal as P
import PTSNormalLaws as Laws
import PTSFragments as F
import PTSFragmentsBounds as Fields
import PTSFragmentsTyped as Typed
import PTSFragmentMeasure as M
import CumulativeRestriction as R
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedSubstitutions as S
import CombinatoryNormalContextData as Data
import CombinatoryAnnotatedCode as A
import FragmentStructuralBounds as Bounds
import FragmentOperationBounds as ApplicationBounds
import FragmentFiniteLists
import FragmentCodeBounds as B
import FragmentLeafBounds as Leaf
import FragmentTelescopeEnumeration as Tel
private module Code = A.Syntax A.CatalogueAtom
private variable g a b r : Nat

build-grade : Nat → Nat
build-grade g = Bounds.constructor-grade (suc g)
build-inclusion : (g : Nat) → g ≤ build-grade g
build-inclusion g = ≤-trans ≤-sucℕ (≤-trans ≤-sucℕ (Bounds.constructor-includes (suc g)))
build-context : F.Con g → F.Con (build-grade g)
build-context {g = g} = F.includeCon (build-inclusion g)

module Build {g a b : Nat} (Γ : F.Con g) (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b) where
  private
    context-data = G.Con.telescope (snd (F.readCon Γ))
    domain = G.Ty.code (F.readTy {Γ = Γ} A)
    family = G.Ty.code (F.readTy {Γ = F.extend Γ A} B)
    bounds = Bounds.constructor-bound context-data a b domain family family
      (≤-trans (R.bound Γ) ≤-sucℕ)
      (≤-trans (Fields.type-rank {Γ = Γ} A) ≤-sucℕ)
      (Fields.type-rank {Γ = F.extend Γ A} B)
      (≤-trans (Fields.type-payload {Γ = Γ} A) ≤-sucℕ)
      (Fields.type-payload {Γ = F.extend Γ A} B)
      (Fields.type-payload {Γ = F.extend Γ A} B)

  product : F.Ty (build-context Γ) (max (suc a) b)
  product = R.bounded (P.Pi (F.readTy {Γ = Γ} A) (F.readTy {Γ = F.extend Γ A} B))
    (max-least (fst (snd (snd bounds))) (fst bounds))

  function : F.TmAt (F.extend Γ A) B → F.TmAt (build-context Γ) product
  function t = R.bounded (P.lam (F.readTy {Γ = Γ} A) (F.readAt {Γ = F.extend Γ A} {A = B} t))
    (fst (snd (Bounds.constructor-bound context-data a b domain family (G.Tm.code (R.value t))
      (≤-trans (R.bound Γ) ≤-sucℕ)
      (≤-trans (Fields.type-rank {Γ = Γ} A) ≤-sucℕ)
      (Fields.type-rank {Γ = F.extend Γ A} B)
      (≤-trans (Fields.type-payload {Γ = Γ} A) ≤-sucℕ)
      (Fields.type-payload {Γ = F.extend Γ A} B) (R.bound t))))

Pi : (Γ : F.Con g) (A : F.Ty Γ a) → F.Ty (F.extend Γ A) b → F.Ty (build-context Γ) (max (suc a) b)
Pi = Build.product
lam : (Γ : F.Con g) (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b)
  → F.TmAt (F.extend Γ A) B → F.TmAt (build-context Γ) (Pi Γ A B)
lam = Build.function

Pi-data : (Γ : F.Con g) (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b)
  → F.readTy {Γ = build-context Γ} (Pi Γ A B) ≡ P.Pi (R.value A) (R.value B)
Pi-data Γ A B = refl
lam-data : (Γ : F.Con g) (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b) (t : F.TmAt (F.extend Γ A) B)
  → F.readAt {Γ = build-context Γ} {A = Pi Γ A B} (lam Γ A B t) ≡ P.lam (R.value A) (R.value t)
lam-data Γ A B t = refl

reindex-grade : Nat → Nat
reindex-grade = Bounds.reindex-grade
action-context : F.Con g → F.Con (reindex-grade g)
action-context {g = g} = F.includeCon (Bounds.reindex-includes g)

subTy : {Γ Δ : F.Con g} → F.Ty Δ r → F.Sub Γ Δ → F.Ty (action-context Γ) r
subTy {g = g} {r = r} {Γ = Γ} {Δ = Δ} A σ = R.bounded (P.subTy (R.value A) (R.value σ))
  (max-least (≤-trans (Fields.type-rank {Γ = Δ} A) (Bounds.reindex-includes g))
    (Bounds.reindex-bound (G.Con.telescope (snd (F.readCon Γ))) (G.Con.telescope (snd (F.readCon Δ)))
      (S.Sub.images (R.value σ)) (G.Ty.code (R.value A)) (R.bound Γ) (R.bound Δ)
      (Fields.image-payload {Γ = Γ} {Δ = Δ} σ) (Fields.type-payload {Γ = Δ} A)))

subAt : {Γ Δ : F.Con g} {A : F.Ty Δ r} → F.TmAt Δ A → (σ : F.Sub Γ Δ)
  → F.TmAt (action-context Γ) (subTy {Γ = Γ} {Δ = Δ} A σ)
subAt {Γ = Γ} {Δ = Δ} t σ = R.bounded (P.subAt (R.value t) (R.value σ))
  (Bounds.reindex-bound (G.Con.telescope (snd (F.readCon Γ))) (G.Con.telescope (snd (F.readCon Δ)))
    (S.Sub.images (R.value σ)) (G.Tm.code (R.value t)) (R.bound Γ) (R.bound Δ)
    (Fields.image-payload {Γ = Γ} {Δ = Δ} σ) (R.bound t))

subTm : {Γ Δ : F.Con g} → F.Tm Δ → F.Sub Γ Δ → F.Tm (action-context Γ)
subTm {Γ = Γ} {Δ = Δ} t σ = F.embed {Γ = action-context Γ}
  (subTy {Γ = Γ} {Δ = Δ} ty σ) (subAt {Γ = Γ} {Δ = Δ} {A = ty} tm σ)
  where
  ty : F.Ty Δ (G.Value.rank (R.value t))
  ty = R.bounded (G.Value.type (R.value t)) (≤-trans (max-left _ _) (R.bound t))
  tm : F.TmAt Δ ty
  tm = R.bounded (G.Value.term (R.value t)) (≤-trans (max-right _ _) (R.bound t))

private
  images-agree : ∀ {n m} (σ : Fin m → Code.Code n) → Tel.image-measure σ ≡ M.images σ
  images-agree {m = zero} σ = refl
  images-agree {m = suc m} σ = cong (max (B.measure (σ fzero))) (images-agree (λ i → σ (fsuc i)))

comp : {Γ Δ Θ : F.Con g} → F.Sub Δ Θ → F.Sub Γ Δ → F.Sub (action-context Γ) (action-context Θ)
comp {g = g} {Γ = Γ} {Δ = Δ} {Θ = Θ} σ τ = R.bounded (P.comp (R.value σ) (R.value τ))
  (subst (_≤ reindex-grade g) (images-agree (S.Sub.images (P.comp (R.value σ) (R.value τ))))
   (Bounds.composition-bound (G.Con.telescope (snd (F.readCon Γ))) (G.Con.telescope (snd (F.readCon Δ)))
    (S.Sub.images (R.value σ)) (S.Sub.images (R.value τ)) (R.bound Γ) (R.bound Δ)
    (Fields.image-payload {Γ = Δ} {Δ = Θ} σ) (Fields.image-payload {Γ = Γ} {Δ = Δ} τ)))

subTy-data : {Γ Δ : F.Con g} (A : F.Ty Δ r) (σ : F.Sub Γ Δ)
  → F.readTy {Γ = action-context Γ} (subTy {Γ = Γ} {Δ = Δ} A σ) ≡ P.subTy (R.value A) (R.value σ)
subTy-data A σ = refl
subAt-data : {Γ Δ : F.Con g} {A : F.Ty Δ r} (t : F.TmAt Δ A) (σ : F.Sub Γ Δ)
  → F.readAt {Γ = action-context Γ} {A = subTy {Γ = Γ} {Δ = Δ} A σ} (subAt {Γ = Γ} {Δ = Δ} {A = A} t σ)
    ≡ P.subAt (R.value t) (R.value σ)
subAt-data t σ = refl
subTm-data : {Γ Δ : F.Con g} (t : F.Tm Δ) (σ : F.Sub Γ Δ)
  → F.readTm {Γ = action-context Γ} (subTm {Γ = Γ} {Δ = Δ} t σ) ≡ P.subTm (R.value t) (R.value σ)
subTm-data t σ = refl
comp-data : {Γ Δ Θ : F.Con g} (σ : F.Sub Δ Θ) (τ : F.Sub Γ Δ)
  → F.readSub {Γ = action-context Γ} {Δ = action-context Θ} (comp {Γ = Γ} {Δ = Δ} {Θ = Θ} σ τ)
    ≡ P.comp (R.value σ) (R.value τ)
comp-data σ τ = refl

leaf-grade : Nat → Nat
leaf-grade g = suc (suc g)
leaf-inclusion : (g : Nat) → g ≤ leaf-grade g
leaf-inclusion g = ≤-trans ≤-sucℕ ≤-sucℕ
leaf-context : F.Con g → F.Con (leaf-grade g)
leaf-context {g = g} = F.includeCon (leaf-inclusion g)

U : (Γ : F.Con g) (i : Nat) → i ≤ g → F.Ty (leaf-context Γ) zero
U Γ i pi = R.bounded (P.U i) (Leaf.universe-bound {n = P.length (F.readCon Γ)} i pi)

codeOf : (Γ : F.Con g) (A : F.Ty Γ r)
  → F.TmAt (leaf-context Γ) (U Γ r (Fields.type-rank {Γ = Γ} A))
codeOf {g = g} Γ A = R.bounded (P.codeOf (R.value A))
  (≤-trans (Fields.type-payload {Γ = Γ} A) (leaf-inclusion g))

El : (Γ : F.Con g) (i : Nat) (pi : i ≤ g)
  → F.TmAt (leaf-context Γ) (U Γ i pi) → F.Ty (leaf-context Γ) i
El {g = g} Γ i pi t = R.bounded (P.El i (R.value t))
  (max-least (≤-trans pi (leaf-inclusion g)) (R.bound t))

univ : (Γ : F.Con g) (i : Nat) → i ≤ g → F.Tm (leaf-context Γ)
univ {g = g} Γ i pi = R.bounded (P.univ i)
  (max-least (suc-≤-suc (suc-≤-suc zero-≤)) (Leaf.universe-bound {n = P.length (F.readCon Γ)} i pi))

id : (Γ : F.Con g) → F.Sub (leaf-context Γ) (leaf-context Γ)
id {g = g} Γ = R.bounded P.id (subst (_≤ leaf-grade g)
  (images-agree (S.Sub.images (P.id {Γ = F.readCon Γ})))
  (≤-trans Leaf.identity-bound (≤-trans (suc-≤-suc (Fields.scope Γ)) ≤-sucℕ)))

empty-sub : (Γ : F.Con g) → F.Sub Γ F.empty
empty-sub Γ = R.bounded P.ε-sub zero-≤

projection-context : (Γ : F.Con g) → F.Ty Γ r → F.Con (leaf-grade g)
projection-context Γ A = F.includeCon ≤-sucℕ (F.extend Γ A)
p : (Γ : F.Con g) (A : F.Ty Γ r) → F.Sub (projection-context Γ A) (leaf-context Γ)
p {g = g} Γ A = R.bounded (P.p (R.value A)) (subst (_≤ leaf-grade g)
  (images-agree (S.Sub.images (P.p {Γ = F.readCon Γ} (R.value A))))
  (≤-trans Leaf.projection-bound (suc-≤-suc (suc-≤-suc (Fields.scope Γ)))))

pair-grade : Nat → Nat → Nat
pair-grade g gx = max (suc g) gx
pair-source : (gx : Nat) → F.Con g → F.Con (pair-grade g gx)
pair-source {g = g} gx = F.includeCon (≤-trans ≤-sucℕ (max-left (suc g) gx))
pair-target : (gx : Nat) (Δ : F.Con g) → F.Ty Δ r → F.Con (pair-grade g gx)
pair-target {g = g} gx Δ A = F.includeCon (max-left (suc g) gx) (F.extend Δ A)

pair : {g gx : Nat} (Γ Δ : F.Con g) (A : F.Ty Δ r) (σ : F.Sub Γ Δ)
  → Typed.Fibre gx (F.readCon Γ) (P.subTy (R.value A) (R.value σ))
  → F.Sub (pair-source gx Γ) (pair-target gx Δ A)
pair {g = g} {gx = gx} Γ Δ A σ x = R.bounded (P.pair (R.value A) (R.value σ) (R.value x))
  (subst (_≤ pair-grade g gx) (images-agree (S.Sub.images (P.pair (R.value A) (R.value σ) (R.value x))))
    (Leaf.pair-bound (S.Sub.images (R.value σ)) (G.Tm.code (R.value x))
      (subst (_≤ pair-grade g gx) (sym (images-agree (S.Sub.images (R.value σ))))
        (≤-trans (R.bound σ) (≤-trans ≤-sucℕ (max-left (suc g) gx))))
      (≤-trans (Typed.term-bound x) (max-right (suc g) gx))))

first : (Γ Δ : F.Con g) (A : F.Ty Δ r)
  → F.Sub (F.includeCon ≤-sucℕ Γ) (F.extend Δ A)
  → F.Sub (F.includeCon ≤-sucℕ Γ) (F.includeCon ≤-sucℕ Δ)
first {g = g} Γ Δ A σ = R.bounded (P.p₁ (R.value A) (R.value σ))
  (subst (_≤ suc g) (images-agree (S.Sub.images (P.p₁ (R.value A) (R.value σ))))
    (≤-trans (Leaf.first-bound (S.Sub.images (R.value σ)))
      (subst (_≤ suc g) (sym (images-agree (S.Sub.images (R.value σ)))) (R.bound σ))))

second-type : (Γ Δ : F.Con g) (A : F.Ty Δ r)
  → (σ : F.Sub (F.includeCon ≤-sucℕ Γ) (F.extend Δ A))
  → F.Ty (action-context (F.includeCon ≤-sucℕ Γ)) r
second-type Γ Δ A σ = subTy {Γ = F.includeCon ≤-sucℕ Γ} {Δ = F.includeCon ≤-sucℕ Δ}
  (F.includeTy {Γ = Δ} ≤-sucℕ A) (first Γ Δ A σ)

second : (Γ Δ : F.Con g) (A : F.Ty Δ r)
  → (σ : F.Sub (F.includeCon ≤-sucℕ Γ) (F.extend Δ A))
  → F.TmAt (action-context (F.includeCon ≤-sucℕ Γ)) (second-type Γ Δ A σ)
second {g = g} Γ Δ A σ = R.bounded (P.p₂ (R.value A) (R.value σ))
  (≤-trans (≤-trans (Leaf.last-bound (S.Sub.images (R.value σ)))
    (subst (_≤ suc g) (sym (images-agree (S.Sub.images (R.value σ)))) (R.bound σ)))
    (Bounds.reindex-includes (suc g)))

U-data : (Γ : F.Con g) (i : Nat) (pi : i ≤ g) → F.readTy {Γ = leaf-context Γ} (U Γ i pi) ≡ P.U i
U-data Γ i pi = refl
codeOf-data : (Γ : F.Con g) (A : F.Ty Γ r)
  → F.readAt {Γ = leaf-context Γ} {A = U Γ r (Fields.type-rank {Γ = Γ} A)} (codeOf Γ A) ≡ P.codeOf (R.value A)
codeOf-data Γ A = refl
El-data : (Γ : F.Con g) (i : Nat) (pi : i ≤ g) (t : F.TmAt (leaf-context Γ) (U Γ i pi))
  → F.readTy {Γ = leaf-context Γ} (El Γ i pi t) ≡ P.El i (R.value t)
El-data Γ i pi t = refl
id-data : (Γ : F.Con g) → F.readSub {Γ = leaf-context Γ} {Δ = leaf-context Γ} (id Γ) ≡ P.id
id-data Γ = refl
p-data : (Γ : F.Con g) (A : F.Ty Γ r)
  → F.readSub {Γ = projection-context Γ A} {Δ = leaf-context Γ} (p Γ A) ≡ P.p (R.value A)
p-data Γ A = refl
pair-data : {g gx : Nat} (Γ Δ : F.Con g) (A : F.Ty Δ r) (σ : F.Sub Γ Δ)
  (x : Typed.Fibre gx (F.readCon Γ) (P.subTy (R.value A) (R.value σ)))
  → F.readSub {Γ = pair-source gx Γ} {Δ = pair-target gx Δ A} (pair Γ Δ A σ x)
    ≡ P.pair (R.value A) (R.value σ) (R.value x)
pair-data Γ Δ A σ x = refl
first-data : (Γ Δ : F.Con g) (A : F.Ty Δ r) (σ : F.Sub (F.includeCon ≤-sucℕ Γ) (F.extend Δ A))
  → F.readSub {Γ = F.includeCon ≤-sucℕ Γ} {Δ = F.includeCon ≤-sucℕ Δ} (first Γ Δ A σ)
    ≡ P.p₁ (R.value A) (R.value σ)
first-data Γ Δ A σ = refl
second-data : (Γ Δ : F.Con g) (A : F.Ty Δ r) (σ : F.Sub (F.includeCon ≤-sucℕ Γ) (F.extend Δ A))
  → F.readAt {Γ = action-context (F.includeCon ≤-sucℕ Γ)} {A = second-type Γ Δ A σ} (second Γ Δ A σ)
    ≡ P.p₂ (R.value A) (R.value σ)
second-data Γ Δ A σ = refl

q-type : (Γ : F.Con g) (A : F.Ty Γ r) → F.Ty (action-context (projection-context Γ A)) r
q-type Γ A = subTy {Γ = projection-context Γ A} {Δ = leaf-context Γ}
  (F.includeTy {Γ = Γ} (leaf-inclusion _) A) (p Γ A)
q : (Γ : F.Con g) (A : F.Ty Γ r) → F.TmAt (action-context (projection-context Γ A)) (q-type Γ A)
q {g = g} Γ A = R.bounded (P.q (R.value A))
  (≤-trans (suc-≤-suc (suc-≤-suc zero-≤)) (Bounds.reindex-includes (leaf-grade g)))
q-data : (Γ : F.Con g) (A : F.Ty Γ r)
  → F.readAt {Γ = action-context (projection-context Γ A)} {A = q-type Γ A} (q Γ A) ≡ P.q (R.value A)
q-data Γ A = refl

-- Whole records, not only their code projections, commute with inclusion.
Pi-include : {g h : Nat} (p : g ≤ h) (Γ : F.Con g) (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b)
  → F.includeTy {Γ = build-context Γ} (Bounds.constructor-monotone (suc-≤-suc p)) (Pi Γ A B)
    ≡ Pi (F.includeCon p Γ) (F.includeTy {Γ = Γ} p A)
      (F.includeTy {Γ = F.extend Γ A} (suc-≤-suc p) B)
Pi-include p Γ A B = refl
lam-include : {g h : Nat} (p : g ≤ h) (Γ : F.Con g) (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b)
  (t : F.TmAt (F.extend Γ A) B)
  → F.includeAt {Γ = build-context Γ} {A = Pi Γ A B} (Bounds.constructor-monotone (suc-≤-suc p)) (lam Γ A B t)
    ≡ lam (F.includeCon p Γ) (F.includeTy {Γ = Γ} p A)
      (F.includeTy {Γ = F.extend Γ A} (suc-≤-suc p) B)
      (F.includeAt {Γ = F.extend Γ A} {A = B} (suc-≤-suc p) t)
lam-include p Γ A B t = refl
subTy-include : {g h : Nat} (p : g ≤ h) (Γ Δ : F.Con g) (A : F.Ty Δ r) (σ : F.Sub Γ Δ)
  → F.includeTy {Γ = action-context Γ} (Bounds.reindex-monotone p) (subTy {Γ = Γ} {Δ = Δ} A σ)
    ≡ subTy {Γ = F.includeCon p Γ} {Δ = F.includeCon p Δ}
      (F.includeTy {Γ = Δ} p A) (F.includeSub {Γ = Γ} {Δ = Δ} p σ)
subTy-include p Γ Δ A σ = refl
subAt-include : {g h : Nat} (p : g ≤ h) (Γ Δ : F.Con g) (A : F.Ty Δ r) (t : F.TmAt Δ A) (σ : F.Sub Γ Δ)
  → F.includeAt {Γ = action-context Γ} {A = subTy {Γ = Γ} {Δ = Δ} A σ} (Bounds.reindex-monotone p)
      (subAt {Γ = Γ} {Δ = Δ} {A = A} t σ)
    ≡ subAt {Γ = F.includeCon p Γ} {Δ = F.includeCon p Δ} {A = F.includeTy {Γ = Δ} p A}
      (F.includeAt {Γ = Δ} {A = A} p t) (F.includeSub {Γ = Γ} {Δ = Δ} p σ)
subAt-include p Γ Δ A t σ = refl

-- The actual normal-model equations lift after taking a common grade.
-- This generic principle applies to every sort; it removes only irrelevant
-- bound histories and does not assume equality of unequal normal data.
lift-equation : {X : Set} (weight : X → Nat) {g : Nat} (x y : R.Bounded weight g)
  → R.value x ≡ R.value y → x ≡ y
lift-equation weight x y = R.Restrict.read-injective weight

assoc : (Γ Δ Θ Ξ : F.Con g) (σ : F.Sub Θ Ξ) (τ : F.Sub Δ Θ) (υ : F.Sub Γ Δ)
  → comp {Γ = action-context Γ} {Δ = action-context Δ} {Θ = action-context Ξ}
      (comp {Γ = Δ} {Δ = Θ} {Θ = Ξ} σ τ)
      (F.includeSub {Γ = Γ} {Δ = Δ} (Bounds.reindex-includes g) υ)
    ≡ comp {Γ = action-context Γ} {Δ = action-context Θ} {Θ = action-context Ξ}
      (F.includeSub {Γ = Θ} {Δ = Ξ} (Bounds.reindex-includes g) σ)
      (comp {Γ = Γ} {Δ = Δ} {Θ = Θ} τ υ)
assoc Γ Δ Θ Ξ σ τ υ = R.Restrict.read-injective M.substitution
  (P.assoc (R.value σ) (R.value τ) (R.value υ))

type-id : (Γ : F.Con g) (A : F.Ty Γ r)
  → subTy {Γ = leaf-context Γ} {Δ = leaf-context Γ} (F.includeTy {Γ = Γ} (leaf-inclusion g) A) (id Γ)
    ≡ F.includeTy {Γ = Γ} (≤-trans (leaf-inclusion g) (Bounds.reindex-includes (leaf-grade g))) A
type-id Γ A = R.Restrict.read-injective M.type (P.ty-id (R.value A))

beta-read : {gx : Nat} (Γ : F.Con g) (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b)
  (t : F.TmAt (F.extend Γ A) B) (x : Typed.Fibre gx (F.readCon Γ) (R.value A))
  → PathP (λ i → P.TmAt (F.readCon Γ) (Laws.instantiate-single (R.value A) (R.value B) (R.value x) i))
    (P.app (R.value A) (R.value B)
      (F.readAt {Γ = build-context Γ} {A = Pi Γ A B} (lam Γ A B t)) (R.value x))
    (P.subAt (R.value t) (Laws.single (R.value A) (R.value x)))
beta-read Γ A B t x = Laws.beta (R.value A) (R.value t) (R.value x)


instantiation-grade : Nat → Nat
instantiation-grade g = ApplicationBounds.instantiation-grade (suc g)
private
  instantiation-room : (g : Nat) → g ≤ ApplicationBounds.instantiation-grade g
  instantiation-room g = ≤-trans
    (max-left g (FragmentFiniteLists.maximum
      (λ n → ApplicationBounds.scope-envelope n (ApplicationBounds.allowance g))
      (FragmentFiniteLists.numbers g)))
    (ApplicationBounds.cumulative-includes ApplicationBounds.operation-envelope g)
instantiation-context : F.Con g → F.Con (instantiation-grade g)
instantiation-context {g = g} = F.includeCon (≤-trans ≤-sucℕ (instantiation-room (suc g)))

instantiate : (Γ : F.Con g) (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b)
  → F.TmAt Γ A → F.Ty (instantiation-context Γ) b
instantiate {g = g} {a = a} Γ A B x = R.bounded (P.instantiate (R.value A) (R.value B) (R.value x))
  (max-least (≤-trans (Fields.type-rank {Γ = F.extend Γ A} B) (instantiation-room (suc g)))
    (ApplicationBounds.instantiation-bound (G.Con.telescope (snd (F.readCon Γ))) a
      (G.Ty.code (R.value B)) (G.Tm.code (R.value x)) (≤-trans (R.bound Γ) ≤-sucℕ)
      (≤-trans (Fields.type-rank {Γ = Γ} A) ≤-sucℕ)
      (Fields.type-payload {Γ = F.extend Γ A} B) (≤-trans (R.bound x) ≤-sucℕ)))

instantiate-data : (Γ : F.Con g) (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b) (x : F.TmAt Γ A)
  → F.readTy {Γ = instantiation-context Γ} (instantiate Γ A B x)
    ≡ P.instantiate (R.value A) (R.value B) (R.value x)
instantiate-data Γ A B x = refl
instantiate-include : {g h : Nat} (p : g ≤ h) (Γ : F.Con g)
  (A : F.Ty Γ a) (B : F.Ty (F.extend Γ A) b) (x : F.TmAt Γ A)
  → F.includeTy {Γ = instantiation-context Γ} (ApplicationBounds.instantiation-monotone (suc-≤-suc p))
      (instantiate Γ A B x)
    ≡ instantiate (F.includeCon p Γ) (F.includeTy {Γ = Γ} p A)
      (F.includeTy {Γ = F.extend Γ A} (suc-≤-suc p) B) (F.includeAt {Γ = Γ} {A = A} p x)
instantiate-include p Γ A B x = refl
