{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedModelBeta where

-- Application and atom equations in the actual native normal model.
-- All admission premises use the ORIGINAL annotated typing judgment.
open import PTSPrelude
open import BoundedReduction
open import NativeTyping
open import NativeInversion
open import NativePreservation using (type-correct; type-stability; subject-reductions)
open import NativeConfluence using (IsPi; steps-pi-parts; beta-to-normal;
  pi-injective; steps-beta)
open import NativeAlgebra using (beta-app; beta-pi)
open import NativeSubstitution using (weakening)
open import NormalizedFamilies
import NativeBidirectional as Check
import NativeCombinators as C
import NormalizedInference as I
import NormalizedNaturalModel as M
import NormalizedModelAtoms as Atoms
import NormalizedModelCoherence as A
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

-- Ordinary typing in a normal type derives the computed-rank guard.
typed-guard : {Γ : M.Con} {r : Nat} (T : M.Ty Γ r) (t : M.Tm Γ)
  → ∥ Typ (M.context Γ) (I.body t) (term T) ∥₁
  → M.tyOf {Γ} t ≡ (r , T)
typed-guard {Γ} T t p =
  cong (M.tyOf {Γ}) (I.tm-path {Γ = M.context Γ}
    {t = t} {u = I.from-normal (normal-at (I.body t) (I.body-normal t) p)} refl)
  ∙ M.embed-type {Γ = Γ} T (normal-at (I.body t) (I.body-normal t) p)

private
  certificate : {Γ : M.Con} {r : Nat} (f x : M.Tm Γ)
    (T : Term (M.length Γ)) → IsPi T → Normal T
    → Typ (M.context Γ) T (U r) → Typ (M.context Γ) (I.body f) T
    → {D : Term (M.length Γ)} {E : Term (suc (M.length Γ))}
    → Typ (M.context Γ) (I.body f) (pi D E)
    → Typ (M.context Γ) (I.body x) D → A.Ap {Γ} f x
  certificate {Γ} f x (pi D E) h (nD , nE) pT pf qf qx
    with pi-inversion pT
  ... | a , b , pD , pE , e = A.ap ((a , D′) , (b , E′))
    (typed-guard {Γ} (M.Pi {Γ} D′ E′) f ∣ pf ∣₁)
    (typed-guard {Γ} D′ x
      ∣ conversion qx pD (fst (pi-injective (uniqueness qf pf))) ∣₁)
    where
    D′ : M.Ty Γ a
    D′ = normal-at D nD ∣ pD ∣₁
    E′ : M.Ty (M.ext Γ D′) b
    E′ = normal-at E nE ∣ pE ∣₁
  certificate f x (U i) ()
  certificate f x (var i) ()
  certificate f x (lam D t) ()
  certificate f x (app t u) ()

-- BEGINNORMALAPADMISSION
-- A certificate is DERIVED from source typing, including both hidden ranks.
application-certificate : {Γ : M.Con} (f x : M.Tm Γ)
  {T : Term (M.length Γ)}
  → Typ (M.context Γ) (app (I.body f) (I.body x)) T → A.Ap {Γ} f x
application-certificate {Γ} f x p with app-inversion p
... | D , E , pf , px , e with Check.from-typing (M.wellformed Γ) pf
... | Check.inferred T nT r pT qf = certificate {Γ} f x T
  (fst (steps-pi-parts (beta-to-normal (uniqueness pf qf) nT) tt))
  nT pT qf pf px
-- ENDNORMALAPADMISSION

-- A typable normal representative of a typed subject has its ORIGINAL type.
normal-typing : {Γ : M.Con} {t T : Term (M.length Γ)} (u : M.Tm Γ)
  → Typ (M.context Γ) t T → ∥ Beta t (I.body u) ∥₁
  → ∥ Typ (M.context Γ) (I.body u) T ∥₁
normal-typing {Γ} u p e = PT.rec2 squash₁
  (λ q b → ∣ conversion q (snd (type-correct (M.wellformed Γ) p))
    (beta-sym (type-stability (M.wellformed Γ) p q b)) ∣₁)
  (I.has-type (M.wellformed Γ) u) e

-- Native beta plus uniqueness of normal representatives gives whole-record
-- equality; the proof-bearing Tm is a set, not a bare syntax projection.
normal-path : {Γ : M.Con} (t u : M.Tm Γ)
  → ∥ Beta (I.body t) (I.body u) ∥₁ → t ≡ u
normal-path {Γ} t u e = I.tm-path {Γ = M.context Γ}
  {t = t} {u = u} (normal-equal (I.body-normal t) (I.body-normal u) e)

application-sound : {Γ : M.Con} {f x : M.Tm Γ} (d : A.Ap {Γ} f x)
  {F X : Term (M.length Γ)} → ∥ Beta F (I.body f) ∥₁
  → ∥ Beta X (I.body x) ∥₁ → ∥ Beta (app F X) (I.body (A.runAp {Γ} d)) ∥₁
application-sound {Γ} d p q = PT.rec3 squash₁
  (λ e h s → ∣ beta-trans (beta-app e h) s ∣₁) p q (A.runAp-sound {Γ} d)

-- Exact path laws for the public semantic operation, at ANY valid choices
-- of application certificates. No result-type equality is a premise.
K-apply-beta : (Γ : M.Con) (a b : Nat) (A B x y : M.Tm Γ)
  (dA : A.Ap {Γ} (fst (Atoms.K Γ a b)) A)
  (dB : A.Ap {Γ} (A.runAp {Γ} dA) B)
  (dx : A.Ap {Γ} (A.runAp {Γ} dB) x)
  (dy : A.Ap {Γ} (A.runAp {Γ} dx) y)
  → A.runAp {Γ} dy ≡ x
K-apply-beta Γ a b A B x y dA dB dx dy = normal-path {Γ} (A.runAp {Γ} dy) x
  (PT.map (λ p → beta-trans (beta-sym p)
    (steps-beta (C.K-beta a b (I.body A) (I.body B) (I.body x) (I.body y))))
    (application-sound {Γ} dy
      (application-sound {Γ} dx
        (application-sound {Γ} dB (A.runAp-sound {Γ} dA) ∣ beta-refl ∣₁)
        ∣ beta-refl ∣₁) ∣ beta-refl ∣₁))

S-apply-beta : (Γ : M.Con) (a b c : Nat) (A B C f g x : M.Tm Γ)
  (dA : A.Ap {Γ} (fst (Atoms.S Γ a b c)) A)
  (dB : A.Ap {Γ} (A.runAp {Γ} dA) B)
  (dC : A.Ap {Γ} (A.runAp {Γ} dB) C)
  (df : A.Ap {Γ} (A.runAp {Γ} dC) f)
  (dg : A.Ap {Γ} (A.runAp {Γ} df) g)
  (dx : A.Ap {Γ} (A.runAp {Γ} dg) x)
  (fx : A.Ap {Γ} f x) (gx : A.Ap {Γ} g x)
  (fgx : A.Ap {Γ} (A.runAp {Γ} fx) (A.runAp {Γ} gx))
  → A.runAp {Γ} dx ≡ A.runAp {Γ} fgx
S-apply-beta Γ a b c A B C f g x dA dB dC df dg dx fx gx fgx =
  normal-path {Γ} (A.runAp {Γ} dx) (A.runAp {Γ} fgx)
    (PT.rec2 squash₁ (λ p q → ∣ beta-trans (beta-sym p)
      (beta-trans (steps-beta (C.S-beta a b c (I.body A) (I.body B) (I.body C)
        (I.body f) (I.body g) (I.body x))) q) ∣₁)
      (application-sound {Γ} dx
        (application-sound {Γ} dg
          (application-sound {Γ} df
            (application-sound {Γ} dC
              (application-sound {Γ} dB (A.runAp-sound {Γ} dA) ∣ beta-refl ∣₁)
              ∣ beta-refl ∣₁) ∣ beta-refl ∣₁) ∣ beta-refl ∣₁) ∣ beta-refl ∣₁)
      (application-sound {Γ} fgx (A.runAp-sound {Γ} fx) (A.runAp-sound {Γ} gx)))

-- Applicative trees retain actual semantic leaves. They do not introduce
-- binders or a replacement typing relation, and are not the source QIIRT.
infixl 30 _·_
data Tree (Γ : M.Con) : Set where
  leaf : M.Tm Γ → Tree Γ
  _·_ : Tree Γ → Tree Γ → Tree Γ

erase : {Γ : M.Con} → Tree Γ → Term (M.length Γ)
erase (leaf t) = I.body t
erase (f · x) = app (erase f) (erase x)

record Evaluation {Γ : M.Con} (t : Tree Γ) : Set where
  constructor evaluated
  field
    value : M.Tm Γ
    sound : ∥ Beta (erase t) (I.body value) ∥₁
open Evaluation public

-- BEGINNORMALTREEEVALUATION
-- Each application uses the public normalizing operation runAp. Its
-- certificate comes from ORIGINAL typing of this tree, never its result.
evaluate : {Γ : M.Con} (t : Tree Γ) {T : Term (M.length Γ)}
  → Typ (M.context Γ) (erase t) T → Evaluation t
evaluate (leaf t) p = evaluated t ∣ beta-refl ∣₁
evaluate {Γ} (f · x) p with app-inversion p
... | D , E , pf , px , e with evaluate {Γ} f pf | evaluate {Γ} x px
... | evaluated v ev | evaluated u eu = evaluated (A.runAp {Γ} d)
  (PT.rec3 squash₁ (λ q r s → ∣ beta-trans (beta-app q r) s ∣₁)
    ev eu (A.runAp-sound {Γ} d))
  where
  d : A.Ap {Γ} v u
  d = PT.rec2 (A.ap-isProp {Γ})
    (λ q r → application-certificate {Γ} v u (application q r))
    (normal-typing {Γ} v pf ev) (normal-typing {Γ} u px eu)
-- ENDNORMALTREEEVALUATION

evaluate-typed : {Γ : M.Con} (t : Tree Γ) {T : Term (M.length Γ)}
  (p : Typ (M.context Γ) (erase t) T)
  → ∥ Typ (M.context Γ) (I.body (value (evaluate {Γ} t p))) T ∥₁
evaluate-typed {Γ} t p = normal-typing {Γ} (value (evaluate {Γ} t p)) p
  (sound (evaluate {Γ} t p))

evaluate-beta : {Γ : M.Con} (t u : Tree Γ)
  {T U′ : Term (M.length Γ)} (p : Typ (M.context Γ) (erase t) T)
  (q : Typ (M.context Γ) (erase u) U′) → Beta (erase t) (erase u)
  → value (evaluate {Γ} t p) ≡ value (evaluate {Γ} u q)
evaluate-beta {Γ} t u p q e = normal-path {Γ}
  (value (evaluate {Γ} t p)) (value (evaluate {Γ} u q))
  (PT.rec2 squash₁ (λ s r → ∣ beta-trans (beta-sym s) (beta-trans e r) ∣₁)
    (sound (evaluate {Γ} t p)) (sound (evaluate {Γ} u q)))

evaluate-independent : {Γ : M.Con} (t : Tree Γ)
  {T U′ : Term (M.length Γ)} (p : Typ (M.context Γ) (erase t) T)
  (q : Typ (M.context Γ) (erase t) U′)
  → value (evaluate {Γ} t p) ≡ value (evaluate {Γ} t q)
evaluate-independent {Γ} t p q = evaluate-beta {Γ} t t p q beta-refl

-- Comparison with ANY valid public application certificate, not only the
-- certificate selected by evaluation. Its annotated parameters are unique.
evaluate-app : {Γ : M.Con} (f x : Tree Γ) {T F X : Term (M.length Γ)}
  (p : Typ (M.context Γ) (erase (f · x)) T)
  (pf : Typ (M.context Γ) (erase f) F) (px : Typ (M.context Γ) (erase x) X)
  (d : A.Ap {Γ} (value (evaluate {Γ} f pf)) (value (evaluate {Γ} x px)))
  → value (evaluate {Γ} (f · x) p) ≡ A.runAp {Γ} d
evaluate-app {Γ} f x p pf px d = normal-path {Γ}
  (value (evaluate {Γ} (f · x) p)) (A.runAp {Γ} d)
  (PT.rec2 squash₁ (λ q r → ∣ beta-trans (beta-sym q) r ∣₁)
    (sound (evaluate {Γ} (f · x) p))
    (PT.rec3 squash₁ (λ q r s → ∣ beta-trans (beta-app q r) s ∣₁)
      (sound (evaluate {Γ} f pf)) (sound (evaluate {Γ} x px))
      (A.runAp-sound {Γ} d)))

evaluate-ranked-beta : {Γ : M.Con} (t u : Tree Γ)
  {T U′ : Term (M.length Γ)} (p : Typ (M.context Γ) (erase t) T)
  (q : Typ (M.context Γ) (erase u) U′) → Beta (erase t) (erase u)
  → M.tyOf {Γ} (value (evaluate {Γ} t p))
    ≡ M.tyOf {Γ} (value (evaluate {Γ} u q))
evaluate-ranked-beta {Γ} t u p q e = cong (M.tyOf {Γ})
  (evaluate-beta {Γ} t u p q e)

run : {Γ : M.Con} (t : Tree Γ) {T : Term (M.length Γ)}
  → ∥ Typ (M.context Γ) (erase t) T ∥₁ → M.Tm Γ
run {Γ} t = PT.rec→Set (I.tm-isSet {Γ = M.context Γ})
  (λ p → value (evaluate {Γ} t p)) (evaluate-independent {Γ} t)

run-sound : {Γ : M.Con} (t : Tree Γ) {T : Term (M.length Γ)}
  (p : ∥ Typ (M.context Γ) (erase t) T ∥₁)
  → ∥ Beta (erase t) (I.body (run {Γ} t p)) ∥₁
run-sound {Γ} t = PT.elim (λ _ → squash₁) (λ p → sound (evaluate {Γ} t p))

run-typed : {Γ : M.Con} (t : Tree Γ) {T : Term (M.length Γ)}
  (p : ∥ Typ (M.context Γ) (erase t) T ∥₁)
  → ∥ Typ (M.context Γ) (I.body (run {Γ} t p)) T ∥₁
run-typed {Γ} t = PT.elim (λ _ → squash₁) (evaluate-typed {Γ} t)

evaluate-reduction : {Γ : M.Con} (t u : Tree Γ)
  {T : Term (M.length Γ)} (p : Typ (M.context Γ) (erase t) T)
  (e : Steps (erase t) (erase u))
  → value (evaluate {Γ} t p) ≡ value (evaluate {Γ} u
      (subject-reductions (M.wellformed Γ) p e))
evaluate-reduction {Γ} t u p e = evaluate-beta {Γ} t u p
  (subject-reductions (M.wellformed Γ) p e) (steps-beta e)

KTree : (Γ : M.Con) (a b : Nat) (A B x y : M.Tm Γ) → Tree Γ
KTree Γ a b A B x y =
  leaf (fst (Atoms.K Γ a b)) · leaf A · leaf B · leaf x · leaf y

STree : (Γ : M.Con) (a b c : Nat) (A B C f g x : M.Tm Γ) → Tree Γ
STree Γ a b c A B C f g x =
  leaf (fst (Atoms.S Γ a b c)) · leaf A · leaf B · leaf C · leaf f · leaf g · leaf x

distributed : {Γ : M.Con} (f g x : M.Tm Γ) → Tree Γ
distributed f g x = (leaf f · leaf x) · (leaf g · leaf x)

-- BEGINNORMALMODELBETA
-- All ranks and arguments are arbitrary. Only source Typ is supplied;
-- each intermediate application and the complete result rank are derived.
K-beta : (Γ : M.Con) (a b : Nat) (A B x y : M.Tm Γ)
  {T : Term (M.length Γ)} (p : Typ (M.context Γ) (erase (KTree Γ a b A B x y)) T)
  → value (evaluate {Γ} (KTree Γ a b A B x y) p) ≡ x
K-beta Γ a b A B x y p = evaluate-reduction {Γ}
  (KTree Γ a b A B x y) (leaf x) p
  (C.K-beta a b (I.body A) (I.body B) (I.body x) (I.body y))

S-beta : (Γ : M.Con) (a b c : Nat) (A B C f g x : M.Tm Γ)
  {T : Term (M.length Γ)} (p : Typ (M.context Γ)
    (erase (STree Γ a b c A B C f g x)) T)
  → value (evaluate {Γ} (STree Γ a b c A B C f g x) p)
    ≡ value (evaluate {Γ} (distributed f g x)
      (subject-reductions (M.wellformed Γ) p
        (C.S-beta a b c (I.body A) (I.body B) (I.body C)
          (I.body f) (I.body g) (I.body x))))
S-beta Γ a b c A B C f g x p = evaluate-reduction {Γ}
  (STree Γ a b c A B C f g x) (distributed f g x) p
  (C.S-beta a b c (I.body A) (I.body B) (I.body C)
    (I.body f) (I.body g) (I.body x))
-- ENDNORMALMODELBETA

-- The product atom needs only a normal domain and its universe-valued
-- family. All source typing and decoding guards are constructed here.
module Product (Γ : M.Con) {a b : Nat} (D : M.Ty Γ a)
  (B : M.TmAt Γ (M.Pi {Γ} D (M.universe {M.ext Γ D} b))) where

  family : M.Ty (M.ext Γ D) b
  family = normalizeProof (M.wellformed (M.ext Γ D))
    (PT.map (λ q → application (weakening q) (lookup-var fzero))
      (typed (M.at {Γ = Γ} (M.Pi {Γ} D (M.universe {M.ext Γ D} b)) B)))

  tree : Tree Γ
  tree = leaf (fst (Atoms.P Γ a b)) · leaf (I.from-normal D) · leaf (fst B)

  source-typed : ∥ Typ (M.context Γ) (erase tree) (U (max (suc a) b)) ∥₁
  source-typed = PT.rec2 squash₁
    (λ p q → ∣ application (application (C.P-typed (M.context Γ) a b) p) q ∣₁)
    (typed D)
    (typed (M.at {Γ = Γ} (M.Pi {Γ} D (M.universe {M.ext Γ D} b)) B))

  result : M.Tm Γ
  result = run {Γ} tree source-typed

  result-type : M.tyOf {Γ} result ≡ (zero , M.universe {Γ} (max (suc a) b))
  result-type = typed-guard {Γ} (M.universe {Γ} (max (suc a) b)) result
    (run-typed {Γ} tree source-typed)

  family-sound : ∥ Beta (app (shift (I.body (fst B))) (var fzero)) (term family) ∥₁
  family-sound = normalizeProof-sound (M.wellformed (M.ext Γ D))
    (PT.map (λ q → application (weakening q) (lookup-var fzero))
      (typed (M.at {Γ = Γ} (M.Pi {Γ} D (M.universe {M.ext Γ D} b)) B)))

  apply-beta : result ≡ I.from-normal (M.Pi {Γ} D family)
  apply-beta = normal-path {Γ} result (I.from-normal (M.Pi {Γ} D family))
    (PT.rec2 squash₁ (λ p q → ∣ beta-trans (beta-sym p)
      (beta-trans (steps-beta (C.P-beta a b (term D) (I.body (fst B))))
        (beta-pi beta-refl q)) ∣₁) (run-sound {Γ} tree source-typed) family-sound)

  -- The literal P equation is a TYPE equation after universe decoding.
  decode-beta : M.El {Γ} (max (suc a) b) result result-type ≡ M.Pi {Γ} D family
  decode-beta = nf-path (cong I.body apply-beta)
