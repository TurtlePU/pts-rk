{-# OPTIONS --cubical --safe --guardedness #-}
module DependentBracketImages where

-- A canonical-image component for dependent bracket abstraction. The syntax
-- contains only fixed combinator atoms, variables and application. The image
-- relation recognizes identity-atom/K/S abstraction programs; it does not assert that an
-- arbitrary program belongs to this image or supply general abstraction.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Tactics.NatSolver
import BoundedReduction as Raw
import NativeTyping as Native
import NativeAlgebra as Algebra
import NativeCombinators as Atom
import NativeIdentityCatalogue as Identity
import NativeCatalogueAtoms as Catalogue
import CatalogueBasis as Basis
import CatalogueStages as Stages
import NativeCatalogueTelescope as Telescope
import NativePreservation as Preservation
import DependentCombinatoryMachine as Machine
import DependentCombinatoryReadback as Readback

private
  variable n m : Nat

infixl 30 _·_
data Code (n : Nat) : Set where
  atom : Machine.Head → Code n
  identity-atom : Nat → Code n
  i6 i7 : Nat → Nat → Code n
  p3 : Nat → Nat → Nat → Code n
  classifier-atom : Basis.Atom → Code n
  stage-atom : Stages.Scheme → Code n
  var : Fin n → Code n
  _·_ : Code n → Code n → Code n

expand : Code n → Native.Term n
expand (atom h) = Machine.expand (Machine.head-code h)
expand (identity-atom a) = Identity.subject (Identity.I1 a)
expand (i6 a b) = Catalogue.I6 a b
expand (i7 a b) = Catalogue.I7 a b
expand (p3 a b c) = Catalogue.P3 a b c
expand (classifier-atom h) = Catalogue.classifier h
expand (stage-atom s) = Telescope.subject s
expand (var i) = Raw.var i
expand (f · x) = Raw.app (expand f) (expand x)

rename : (Fin m → Fin n) → Code m → Code n
rename ρ (atom h) = atom h
rename ρ (identity-atom a) = identity-atom a
rename ρ (i6 a b) = i6 a b
rename ρ (i7 a b) = i7 a b
rename ρ (p3 a b c) = p3 a b c
rename ρ (classifier-atom h) = classifier-atom h
rename ρ (stage-atom s) = stage-atom s
rename ρ (var i) = var (ρ i)
rename ρ (f · x) = rename ρ f · rename ρ x

replace : (Fin m → Code n) → Code m → Code n
replace σ (atom h) = atom h
replace σ (identity-atom a) = identity-atom a
replace σ (i6 a b) = i6 a b
replace σ (i7 a b) = i7 a b
replace σ (p3 a b c) = p3 a b c
replace σ (classifier-atom h) = classifier-atom h
replace σ (stage-atom s) = stage-atom s
replace σ (var i) = σ i
replace σ (f · x) = replace σ f · replace σ x

single : Code n → Fin (suc n) → Code n
single x i = Raw.caseFin i x var

expand-rename : (ρ : Fin m → Fin n) (t : Code m)
  → expand (rename ρ t) ≡ Raw.rename ρ (expand t)
expand-rename ρ (atom (Machine.k a b)) = refl
expand-rename ρ (atom (Machine.s a b c)) = refl
expand-rename ρ (atom (Machine.p a b)) = refl
expand-rename ρ (atom (Machine.universe a)) = refl
expand-rename ρ (identity-atom a) = refl
expand-rename ρ (i6 a b) = refl
expand-rename ρ (i7 a b) = refl
expand-rename ρ (p3 a b c) = refl
expand-rename ρ (classifier-atom h) = Catalogue.classifier-rename ρ h
expand-rename ρ (stage-atom s) = Telescope.subject-rename ρ s
expand-rename ρ (var i) = refl
expand-rename ρ (f · x) = cong₂ Raw.app (expand-rename ρ f) (expand-rename ρ x)

expand-replace : (σ : Fin m → Code n) (t : Code m)
  → expand (replace σ t) ≡ Raw.replace (λ i → expand (σ i)) (expand t)
expand-replace σ (atom (Machine.k a b)) = refl
expand-replace σ (atom (Machine.s a b c)) = refl
expand-replace σ (atom (Machine.p a b)) = refl
expand-replace σ (atom (Machine.universe a)) = refl
expand-replace σ (identity-atom a) = refl
expand-replace σ (i6 a b) = refl
expand-replace σ (i7 a b) = refl
expand-replace σ (p3 a b c) = refl
expand-replace σ (classifier-atom h) = Catalogue.classifier-replace (λ i → expand (σ i)) h
expand-replace σ (stage-atom s) = Telescope.subject-replace (λ i → expand (σ i)) s
expand-replace σ (var i) = refl
expand-replace σ (f · x) = cong₂ Raw.app (expand-replace σ f) (expand-replace σ x)

expand-substitute : (b : Code (suc n)) (x : Code n)
  → expand (replace (single x) b) ≡ Raw.substitute (expand b) (expand x)
expand-substitute b x = expand-replace (single x) b
  ∙ Algebra.replace-cong _ (Raw.single (expand x))
    (λ i → Algebra.fin-cases
      (λ i → expand (single x i) ≡ Raw.single (expand x) i) i refl (λ j → refl)) (expand b)

-- Every recursive payload, including domain and family codes, is counted.
nodes : Code n → Nat
nodes (atom _) = 1
nodes (identity-atom _) = 1
nodes (i6 _ _) = 1
nodes (i7 _ _) = 1
nodes (p3 _ _ _) = 1
nodes (classifier-atom _) = 1
nodes (stage-atom _) = 1
nodes (var _) = 1
nodes (f · x) = suc (nodes f + nodes x)

rename-nodes : (ρ : Fin m → Fin n) (t : Code m) → nodes (rename ρ t) ≡ nodes t
rename-nodes ρ (atom _) = refl
rename-nodes ρ (identity-atom _) = refl
rename-nodes ρ (i6 _ _) = refl
rename-nodes ρ (i7 _ _) = refl
rename-nodes ρ (p3 _ _ _) = refl
rename-nodes ρ (classifier-atom _) = refl
rename-nodes ρ (stage-atom _) = refl
rename-nodes ρ (var _) = refl
rename-nodes ρ (f · x) = cong suc (cong₂ _+_ (rename-nodes ρ f) (rename-nodes ρ x))

-- The body index is another binder-free code in the extended scope. These
-- are literal source patterns, with no native normalizer in the invariant.
data Image (A : Code n) : Code n → Code (suc n) → Set where
  identity : (a : Nat) → Image A (identity-atom a · A) (var fzero)
  constant : (r a : Nat) (T t : Code n)
    → Image A (atom (Machine.k r a) · T · A · t) (rename fsuc t)
  application : (a b c : Nat) (B C : Code n)
    {f g : Code n} {fb gb : Code (suc n)}
    → Image A f fb → Image A g gb
    → Image A (atom (Machine.s a b c) · A · B · C · f · g) (fb · gb)

-- The parser inspects source code, not a derivation. Its recursive calls
-- are literal proper subtrees; every supplied type-family payload is retained.
private
  join : Maybe (Code n) → Maybe (Code n) → Maybe (Code n)
  join (just f) (just x) = just (f · x)
  join _ _ = nothing

unbracket : Code n → Maybe (Code (suc n))
unbracket (identity-atom a · A) = just (var fzero)
unbracket (atom (Machine.k r a) · T · A · t) = just (rename fsuc t)
unbracket (atom (Machine.s a b c) · A · B · C · f · g) = join (unbracket f) (unbracket g)
unbracket _ = nothing

unbracket-complete : {A f : Code n} {b : Code (suc n)} → Image A f b
  → unbracket f ≡ just b
unbracket-complete (identity a) = refl
unbracket-complete (constant r a T t) = refl
unbracket-complete (application a b c B C p q) =
  cong₂ join (unbracket-complete p) (unbracket-complete q)

private
  result : Maybe (Code (suc n)) → Code (suc n)
  result nothing = var fzero
  result (just t) = t

-- The invariant rules out the unused failure branch. Successful computation
-- depends on the source program alone, including when image witnesses differ.
open-image : {A f : Code n} {b : Code (suc n)} → Image A f b → Code (suc n)
open-image {f = f} p = result (unbracket f)

open-exact : {A f : Code n} {b : Code (suc n)} (p : Image A f b)
  → open-image p ≡ b
open-exact p = cong result (unbracket-complete p)

open-proof-independent : {A A′ f : Code n} {b b′ : Code (suc n)}
  (p : Image A f b) (q : Image A′ f b′) → open-image p ≡ open-image q
open-proof-independent p q = refl

private
  gap : {A f : Code n} {b : Code (suc n)} → Image A f b → Nat
  gap {A = A} (identity a) = nodes A
  gap {A = A} (constant r a T t) = 3 + nodes T + nodes A
  gap {A = A} (application a b c B C p q) =
    6 + nodes A + nodes B + nodes C + gap p + gap q

  identity-gap : (a : Nat) → a + 2 ≡ suc (1 + a)
  identity-gap a = solveℕ!

  constant-gap : (a t x : Nat)
    → 3 + t + a + suc x ≡ suc (suc (suc (1 + t) + a) + x)
  constant-gap a t x = solveℕ!

  application-gap : (a b c p q x y : Nat)
    → 6 + a + b + c + p + q + suc (suc (x + y))
      ≡ 6 + a + b + c + (p + suc x) + (q + suc y)
  application-gap a b c p q x y = solveℕ!

  application-shape : (a b c f g : Nat)
    → 6 + a + b + c + f + g
      ≡ suc (suc (suc (suc (suc (1 + a) + b) + c) + f) + g)
  application-shape a b c f g = solveℕ!

  gap-exact : {A f : Code n} {b : Code (suc n)} (p : Image A f b)
    → gap p + suc (nodes b) ≡ nodes f
  gap-exact {A = A} (identity a) = identity-gap (nodes A)
  gap-exact {A = A} (constant r a T t) =
    cong (λ z → 3 + nodes T + nodes A + suc z) (rename-nodes fsuc t)
      ∙ constant-gap (nodes A) (nodes T) (nodes t)
  gap-exact {A = A} (application a b c B C {f} {g} {fb} {gb} p q) =
    application-gap (nodes A) (nodes B) (nodes C) (gap p) (gap q) (nodes fb) (nodes gb)
    ∙ cong₂ (λ u v → 6 + nodes A + nodes B + nodes C + u + v) (gap-exact p) (gap-exact q)
    ∙ application-shape (nodes A) (nodes B) (nodes C) (nodes f) (nodes g)

open-smaller : {A f : Code n} {b : Code (suc n)} (p : Image A f b)
  → nodes (open-image p) < nodes f
open-smaller p = gap p , cong (λ z → gap p + suc (nodes z)) (open-exact p) ∙ gap-exact p

private
  Scope : Nat → Nat → Nat
  Scope zero n = n
  Scope (suc d) n = suc (Scope d n)

  weaken : (d : Nat) → Native.Term n → Native.Term (Scope d n)
  weaken zero t = t
  weaken (suc d) t = Raw.shift (weaken d t)

  lifts : ∀ {m n} (d : Nat) → (Fin m → Native.Term n)
    → Fin (Scope d m) → Native.Term (Scope d n)
  lifts zero σ = σ
  lifts (suc d) σ = Raw.liftSubstitution (lifts d σ)

  drop : (d : Nat) (t u : Native.Term n)
    → Raw.replace (lifts d (Raw.single u)) (weaken d (Raw.shift t)) ≡ weaken d t
  drop zero t u = Algebra.substitute-shift t u
  drop (suc d) t u = Algebra.replace-shift (lifts d (Raw.single u))
    (weaken d (Raw.shift t)) ∙ cong Raw.shift (drop d t u)

  drop-three : (t u v w : Native.Term n)
    → Raw.substitute
        (Raw.replace (lifts 1 (Raw.single v))
          (Raw.replace (lifts 2 (Raw.single u)) (weaken 3 t))) w ≡ t
  drop-three t u v w = cong (λ z → Raw.substitute
    (Raw.replace (lifts 1 (Raw.single v)) z) w) (drop 2 t u)
    ∙ cong (λ z → Raw.substitute z w) (drop 1 t v) ∙ drop zero t w

  finish : {t u v : Native.Term n} → u ≡ v → Raw.Steps t u → Raw.Steps t v
  finish e = subst (Raw.Steps _) e

  K-head : (r a : Nat) (T A t : Native.Term n)
    → Raw.Steps (Raw.app (Raw.app (Raw.app (Atom.K r a) T) A) t)
        (Raw.lam A (Raw.shift t))
  K-head r a T A t = finish
    (cong (λ z → Raw.lam z (Raw.shift t)) (Algebra.substitute-shift A t))
    (Raw.next (Raw.app-left (Raw.app-left Raw.beta))
      (Raw.next (Raw.app-left Raw.beta) (Raw.next Raw.beta Raw.done)))

  S-head : (a b c : Nat) (A B C f g : Native.Term n)
    → Raw.Steps (Raw.app (Raw.app (Raw.app (Raw.app (Raw.app (Atom.S a b c) A) B) C) f) g)
        (Raw.lam A (Raw.app (Raw.app (Raw.shift f) (Raw.var fzero))
          (Raw.app (Raw.shift g) (Raw.var fzero))))
  S-head a b c A B C f g = finish
    (cong₂ Raw.lam
      (cong (λ z → Raw.substitute
        (Raw.replace (lifts 1 (Raw.single f)) (Raw.replace (lifts 2 (Raw.single C)) z)) g)
          (drop 3 A B) ∙ drop-three A C f g)
      (cong (λ z → Raw.app (Raw.app z (Raw.var fzero))
        (Raw.app (Raw.shift g) (Raw.var fzero))) (drop 1 f g)))
    (Raw.next (Raw.app-left (Raw.app-left (Raw.app-left (Raw.app-left Raw.beta))))
      (Raw.next (Raw.app-left (Raw.app-left (Raw.app-left Raw.beta)))
        (Raw.next (Raw.app-left (Raw.app-left Raw.beta))
          (Raw.next (Raw.app-left Raw.beta) (Raw.next Raw.beta Raw.done)))))

  opened : {f : Native.Term n} {A : Native.Term n} {b : Native.Term (suc n)}
    → Raw.Steps f (Raw.lam A b)
    → Raw.Steps (Raw.app (Raw.shift f) (Raw.var fzero)) b
  opened {b = b} p = Raw.steps-trans
    (Raw.steps-app (Readback.rename-steps fsuc p) Raw.done)
    (finish (Readback.opening-identity b) (Raw.next Raw.beta Raw.done))

image-sound : {A f : Code n} {b : Code (suc n)} → Image A f b
  → Raw.Steps (expand f) (Raw.lam (expand A) (expand b))
image-sound (identity a) = Raw.next Raw.beta Raw.done
image-sound {A = A} (constant r a T t) = finish
  (cong (Raw.lam (expand A)) (sym (expand-rename fsuc t)))
  (K-head r a (expand T) (expand A) (expand t))
image-sound {A = A} (application a b c B C {f} {g} p q) = Raw.steps-trans
  (S-head a b c (expand A) (expand B) (expand C) (expand f) (expand g))
  (Raw.steps-lam Raw.done (Raw.steps-app (opened (image-sound p)) (opened (image-sound q))))

-- Original typing is preserved without assuming a replacement source
-- typing relation or inferring typability from beta equivalence.
image-typed : {Γ : Native.Context n} {T : Native.Term n}
  {A f : Code n} {b : Code (suc n)} → Native.WellFormed Γ
  → Native.Typ Γ (expand f) T → Image A f b
  → Native.Typ Γ (Raw.lam (expand A) (expand b)) T
image-typed wf hf p = Preservation.subject-reductions wf hf (image-sound p)

-- One hereditary-application operation: open the known canonical image and
-- substitute directly in binder-free syntax. This does not recursively
-- normalize its result, nor does it assume a measure decrease for that result.
apply-image : {A f : Code n} {b : Code (suc n)} → Image A f b → Code n → Code n
apply-image p x = replace (single x) (open-image p)

apply-sound : {A f : Code n} {b : Code (suc n)} (p : Image A f b) (x : Code n)
  → Raw.Steps (expand (f · x)) (expand (apply-image p x))
apply-sound {b = b} p x = Raw.steps-trans
  (Raw.steps-app (image-sound p) Raw.done)
  (finish (sym (expand-substitute b x)
      ∙ cong (λ z → expand (replace (single x) z)) (sym (open-exact p)))
    (Raw.next Raw.beta Raw.done))

apply-typed : {Γ : Native.Context n} {T : Native.Term n}
  {A f x : Code n} {b : Code (suc n)} → Native.WellFormed Γ
  → Native.Typ Γ (expand (f · x)) T → (p : Image A f b)
  → Native.Typ Γ (expand (apply-image p x)) T
apply-typed {x = x} wf h p = Preservation.subject-reductions wf h (apply-sound p x)
