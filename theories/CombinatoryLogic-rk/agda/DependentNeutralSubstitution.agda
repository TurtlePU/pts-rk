{-# OPTIONS --cubical --safe --guardedness #-}
module DependentNeutralSubstitution where

-- Total substitution by neutral source programs on the full strong-image
-- carrier. This is the non-redex-producing branch of hereditary substitution;
-- substituting a function still requires the separate bracket reconstruction.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Empty using (⊥; rec)
import BoundedReduction as Raw
import NativeTyping as Native
import NativeInversion as Inversion
import NativeConfluence as Confluence
import DependentCombinatoryMachine as Machine
open import DependentBracketImages
open import DependentStrongImages

private
  variable l m n : Nat

lift-renaming : (Fin m → Fin n) → Fin (suc m) → Fin (suc n)
lift-renaming = Raw.liftRenaming

lift : (Fin m → Code n) → Fin (suc m) → Code (suc n)
lift σ i = Raw.caseFin i (var fzero) (λ j → rename fsuc (σ j))

rename-shift : (ρ : Fin m → Fin n) (t : Code m)
  → rename (lift-renaming ρ) (rename fsuc t) ≡ rename fsuc (rename ρ t)
rename-shift ρ (atom h) = refl
rename-shift ρ (identity-atom a) = refl
rename-shift ρ (i6 a b) = refl
rename-shift ρ (i7 a b) = refl
rename-shift ρ (p3 a b c) = refl
rename-shift ρ (classifier-atom h) = refl
rename-shift ρ (stage-atom s) = refl
rename-shift ρ (var i) = refl
rename-shift ρ (f · x) = cong₂ _·_ (rename-shift ρ f) (rename-shift ρ x)

replace-shift : (σ : Fin m → Code n) (t : Code m)
  → replace (lift σ) (rename fsuc t) ≡ rename fsuc (replace σ t)
replace-shift σ (atom h) = refl
replace-shift σ (identity-atom a) = refl
replace-shift σ (i6 a b) = refl
replace-shift σ (i7 a b) = refl
replace-shift σ (p3 a b c) = refl
replace-shift σ (classifier-atom h) = refl
replace-shift σ (stage-atom s) = refl
replace-shift σ (var i) = refl
replace-shift σ (f · x) = cong₂ _·_ (replace-shift σ f) (replace-shift σ x)

image-rename : (ρ : Fin m → Fin n) {A f : Code m} {b : Code (suc m)}
  → Image A f b → Image (rename ρ A) (rename ρ f) (rename (lift-renaming ρ) b)
image-rename ρ (identity a) = identity a
image-rename ρ {A = A} (constant r a T t) = subst
  (Image (rename ρ A) (atom _ · rename ρ T · rename ρ A · rename ρ t))
  (sym (rename-shift ρ t)) (constant r a (rename ρ T) (rename ρ t))
image-rename ρ (application a b c B C p q) =
  application a b c (rename ρ B) (rename ρ C) (image-rename ρ p) (image-rename ρ q)

image-replace : (σ : Fin m → Code n) {A f : Code m} {b : Code (suc m)}
  → Image A f b → Image (replace σ A) (replace σ f) (replace (lift σ) b)
image-replace σ (identity a) = identity a
image-replace σ {A = A} (constant r a T t) = subst
  (Image (replace σ A) (atom _ · replace σ T · replace σ A · replace σ t))
  (sym (replace-shift σ t)) (constant r a (replace σ T) (replace σ t))
image-replace σ (application a b c B C p q) =
  application a b c (replace σ B) (replace σ C) (image-replace σ p) (image-replace σ q)

mutual
  strong-rename : (ρ : Fin m → Fin n) {t : Code m} → Strong t → Strong (rename ρ t)
  strong-rename ρ (universe i) = universe i
  strong-rename ρ (neutral p) = neutral (neutral-rename ρ p)
  strong-rename ρ (function p A b) = function (image-rename ρ p)
    (strong-rename ρ A) (strong-rename (lift-renaming ρ) b)
  strong-rename ρ (product a r p A b) = product a r (image-rename ρ p)
    (strong-rename ρ A) (strong-rename (lift-renaming ρ) b)

  neutral-rename : (ρ : Fin m → Fin n) {t : Code m} → Neutral t → Neutral (rename ρ t)
  neutral-rename ρ (free i) = free (ρ i)
  neutral-rename ρ (application f x) = application (neutral-rename ρ f) (strong-rename ρ x)

NeutralEnvironment : (Fin m → Code n) → Set
NeutralEnvironment σ = ∀ i → Neutral (σ i)

lift-environment : {σ : Fin m → Code n} → NeutralEnvironment σ → NeutralEnvironment (lift σ)
lift-environment {σ = σ} env i = Raw.caseFin-rel (λ t _ → Neutral t) i
  (var fzero) (λ j → rename fsuc (σ j)) (var fzero) (λ j → rename fsuc (σ j))
  (free fzero) (λ j → neutral-rename fsuc (env j))

mutual
  strong-replace : (σ : Fin m → Code n) → NeutralEnvironment σ
    → {t : Code m} → Strong t → Strong (replace σ t)
  strong-replace σ env (universe i) = universe i
  strong-replace σ env (neutral p) = neutral (neutral-replace σ env p)
  strong-replace σ env (function p A b) = function (image-replace σ p)
    (strong-replace σ env A) (strong-replace (lift σ) (lift-environment env) b)
  strong-replace σ env (product a r p A b) = product a r (image-replace σ p)
    (strong-replace σ env A) (strong-replace (lift σ) (lift-environment env) b)

  neutral-replace : (σ : Fin m → Code n) → NeutralEnvironment σ
    → {t : Code m} → Neutral t → Neutral (replace σ t)
  neutral-replace σ env (free i) = env i
  neutral-replace σ env (application f x) =
    application (neutral-replace σ env f) (strong-replace σ env x)

single-environment : {x : Code n} → Neutral x → NeutralEnvironment (single x)
single-environment {x = x} p i = Raw.caseFin-rel (λ t _ → Neutral t) i
  x var x var p free

substitute-neutral : {b : Code (suc n)} {x : Code n}
  → Strong b → Neutral x → Strong (replace (single x) b)
substitute-neutral {x = x} b xN = strong-replace (single x) (single-environment xN) b

apply-neutral : {A f x : Code n} {b : Code (suc n)} (p : Image A f b)
  → Strong b → Neutral x → Strong (apply-image p x)
apply-neutral {x = x} p nb nx = subst (λ t → Strong (replace (single x) t))
  (sym (open-exact p)) (substitute-neutral nb nx)

private
  NeutralHead : Code n → Set
  NeutralHead (atom _) = ⊥
  NeutralHead (identity-atom _) = ⊥
  NeutralHead (i6 _ _) = ⊥
  NeutralHead (i7 _ _) = ⊥
  NeutralHead (p3 _ _ _) = ⊥
  NeutralHead (classifier-atom _) = ⊥
  NeutralHead (stage-atom _) = ⊥
  NeutralHead (var _) = Unit
  NeutralHead (f · x) = NeutralHead f

  source-neutral-head : {t : Code n} → Neutral t → NeutralHead t
  source-neutral-head (free i) = tt
  source-neutral-head (application f x) = source-neutral-head f

  -- The image parser inspects at most five applications on the left spine.
  no-image : (f : Code n) → NeutralHead f → unbracket f ≡ nothing
  no-image (atom h) ()
  no-image (identity-atom a) ()
  no-image (i6 a b) ()
  no-image (i7 a b) ()
  no-image (p3 a b c) ()
  no-image (classifier-atom h) ()
  no-image (stage-atom s) ()
  no-image (var i) h = refl
  no-image ((atom h) · x0) ()
  no-image ((identity-atom a) · x0) ()
  no-image ((i6 a b) · x0) ()
  no-image ((i7 a b) · x0) ()
  no-image ((p3 a b c) · x0) ()
  no-image ((classifier-atom h) · x0) ()
  no-image ((stage-atom s) · x0) ()
  no-image ((var i) · x0) h = refl
  no-image (((atom h) · x0) · x1) ()
  no-image (((identity-atom a) · x0) · x1) ()
  no-image (((i6 a b) · x0) · x1) ()
  no-image (((i7 a b) · x0) · x1) ()
  no-image (((p3 a b c) · x0) · x1) ()
  no-image (((classifier-atom h) · x0) · x1) ()
  no-image (((stage-atom s) · x0) · x1) ()
  no-image (((var i) · x0) · x1) h = refl
  no-image ((((atom h) · x0) · x1) · x2) ()
  no-image ((((identity-atom a) · x0) · x1) · x2) ()
  no-image ((((i6 a b) · x0) · x1) · x2) ()
  no-image ((((i7 a b) · x0) · x1) · x2) ()
  no-image ((((p3 a b c) · x0) · x1) · x2) ()
  no-image ((((classifier-atom h) · x0) · x1) · x2) ()
  no-image ((((stage-atom s) · x0) · x1) · x2) ()
  no-image ((((var i) · x0) · x1) · x2) h = refl
  no-image (((((atom h) · x0) · x1) · x2) · x3) ()
  no-image (((((identity-atom a) · x0) · x1) · x2) · x3) ()
  no-image (((((i6 a b) · x0) · x1) · x2) · x3) ()
  no-image (((((i7 a b) · x0) · x1) · x2) · x3) ()
  no-image (((((p3 a b c) · x0) · x1) · x2) · x3) ()
  no-image (((((classifier-atom h) · x0) · x1) · x2) · x3) ()
  no-image (((((stage-atom s) · x0) · x1) · x2) · x3) ()
  no-image (((((var i) · x0) · x1) · x2) · x3) h = refl
  no-image ((((((atom h) · x0) · x1) · x2) · x3) · x4) ()
  no-image ((((((identity-atom a) · x0) · x1) · x2) · x3) · x4) ()
  no-image ((((((i6 a b) · x0) · x1) · x2) · x3) · x4) ()
  no-image ((((((i7 a b) · x0) · x1) · x2) · x3) · x4) ()
  no-image ((((((p3 a b c) · x0) · x1) · x2) · x3) · x4) ()
  no-image ((((((classifier-atom h) · x0) · x1) · x2) · x3) · x4) ()
  no-image ((((((stage-atom s) · x0) · x1) · x2) · x3) · x4) ()
  no-image ((((((var i) · x0) · x1) · x2) · x3) · x4) h = refl
  no-image ((((((f · x0) · x1) · x2) · x3) · x4) · x5) h = refl

  select-application : Code n → Code n → Maybe (Code (suc n)) → Code n
  select-application f x nothing = f · x
  select-application f x (just b) = replace (single x) b

-- The computational result is selected from source code alone. Proofs of
-- strong normality, typing and neutrality affect only its certificates.
apply-neutral-code : Code n → Code n → Code n
apply-neutral-code f x = select-application f x (unbracket f)

record Applied (Γ : Native.Context n) (f x : Code n) (T : Native.Term n) : Set where
  constructor applied
  field
    strong : Strong (apply-neutral-code f x)
    typed : Native.Typ Γ (expand (apply-neutral-code f x)) T
    reduces : Raw.Steps (expand (f · x)) (expand (apply-neutral-code f x))

private
  certify : {Γ : Native.Context n} {f x u : Code n} {T : Native.Term n}
    → u ≡ apply-neutral-code f x → Strong u → Native.Typ Γ (expand u) T
    → Raw.Steps (expand (f · x)) (expand u) → Applied Γ f x T
  certify {Γ = Γ} {f} {x} {T = T} e ns ht red = applied (subst Strong e ns)
    (subst (λ t → Native.Typ Γ (expand t) T) e ht)
    (subst (λ t → Raw.Steps (expand (f · x)) (expand t)) e red)

apply-neutral-total : {Γ : Native.Context n} {f x : Code n}
  {D : Native.Term n} {E : Native.Term (suc n)}
  → Native.WellFormed Γ → Strong f → Neutral x
  → Native.Typ Γ (expand f) (Raw.pi D E) → Native.Typ Γ (expand x) D
  → Applied Γ f x (Raw.substitute E (expand x))
apply-neutral-total wf (universe i) nx hf hx = rec
  (Confluence.sort-not-pi (Inversion.universe-inversion hf))
apply-neutral-total {Γ = Γ} {f = f} {x = x} {E = E} wf (neutral nf) nx hf hx = certify
  {Γ = Γ} {f = f} {x = x} {u = f · x} {T = Raw.substitute E (expand x)}
  (sym (cong (select-application f x) (no-image f (source-neutral-head nf))))
  (neutral (application nf (neutral nx))) (Native.application hf hx) Raw.done
apply-neutral-total {Γ = Γ} {f = f} {x = x} {E = E} wf (function p nA nb) nx hf hx = certify
  {Γ = Γ} {f = f} {x = x} {u = apply-image p x} {T = Raw.substitute E (expand x)}
  (cong (replace (single x)) (open-exact p)
    ∙ sym (cong (select-application f x) (unbracket-complete p)))
  (apply-neutral p nb nx) (apply-typed wf (Native.application hf hx) p) (apply-sound p x)
apply-neutral-total {n = n} {Γ = Γ} {D = D} {E = E} wf
  nf@(product a r {A} {F} p nA nb) nx hf hx = rec
    (product-not-function (readback-typed {Γ = Γ} {t = atom (Machine.p a r) · A · F}
      {T = Raw.pi D E} wf hf nf))
  where
  product-not-function : {A D : Native.Term n} {B E : Native.Term (suc n)}
    → Native.Typ Γ (Raw.pi A B) (Raw.pi D E) → ⊥
  product-not-function h with Inversion.pi-inversion h
  ... | i , j , hA , hB , e = Confluence.sort-not-pi e
