{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedContexts where

-- The finite-context interpretation fixes every out-of-range variable to U0.
-- Thus arbitrary raw fields have a total meaning and finite identity acts as
-- identity on that meaning, without assuming that intermediate fields scope.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionActions as Action
import CombinatoryExpansionEquality as Equality
import CombinatoryRawExpansionData as Raw
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as Lists
open Raw using (Term; Environment; read; lift)
private variable n m : Nat

data Context : Set where
  empty : Context
  extend : Context → Nat → Term → Context

Valid : E.Context n → Environment n → Context → Set
Valid Γ ν empty = ∀ i → ν i ≡ R.U zero
Valid Γ ν (extend c r A) = Valid Γ (λ i → ν (suc i)) c × E.Typing Γ (ν zero) (read (λ i → ν (suc i)) A)

Sorted : Context → Nat → Term → Set
Sorted c r A = ∀ {n} (Γ : E.Context n) (ν : Environment n) → Valid Γ ν c → E.Typing Γ (read ν A) (R.U r)
Typed : Context → Term → Term → Set
Typed c t A = ∀ {n} (Γ : E.Context n) (ν : Environment n) → Valid Γ ν c → E.Typing Γ (read ν t) (read ν A)
Good : Context → Set
Good empty = Unit
Good (extend c r A) = Good c × Sorted c r A
Equal : Context → Term → Term → Set
Equal c t u = ∀ {n} (Γ : E.Context n) (ν : Environment n) → Valid Γ ν c → E.Equal (read ν t) (read ν u)

valid-cong : (Γ : E.Context n) (ν μ : Environment n)
  → (∀ i → ν i ≡ μ i) → (c : Context) → Valid Γ ν c → Valid Γ μ c
valid-cong Γ ν μ p empty v i = sym (p i) ∙ v i
valid-cong Γ ν μ p (extend c r A) (v , h) =
  valid-cong Γ (λ i → ν (suc i)) (λ i → μ (suc i)) (λ i → p (suc i)) c v ,
  subst2 (E.Typing Γ) (p zero) (Raw.read-cong _ _ (λ i → p (suc i)) A) h

valid-rename : {Γ : E.Context n} {Δ : E.Context m} {ρ : Fin n → Fin m}
  → Action.StrictRen Γ Δ ρ → (c : Context) (ν : Environment n)
  → Valid Γ ν c → Valid Δ (λ i → R.rename ρ (ν i)) c
valid-rename {ρ = ρ} h empty ν v i = cong (R.rename ρ) (v i)
valid-rename {Δ = Δ} {ρ = ρ} h (extend c r A) ν (v , p) =
  valid-rename h c (λ i → ν (suc i)) v ,
  subst (E.Typing Δ (R.rename ρ (ν zero))) (Raw.read-rename ρ (λ i → ν (suc i)) A) (Action.rename-typing h p)
valid-replace : {Γ : E.Context n} {Δ : E.Context m} {σ : Fin n → E.Shape m}
  → Action.Pointwise Δ Γ σ → (c : Context) (ν : Environment n)
  → Valid Γ ν c → Valid Δ (λ i → R.replace σ (ν i)) c
valid-replace {σ = σ} h empty ν v i = cong (R.replace σ) (v i)
valid-replace {Δ = Δ} {σ = σ} h (extend c r A) ν (v , p) =
  valid-replace h c (λ i → ν (suc i)) v ,
  subst (E.Typing Δ (R.replace σ (ν zero))) (Raw.read-replace σ (λ i → ν (suc i)) A) (Action.action h p)
valid-lift : (Γ : E.Context n) (ν : Environment n) (c : Context) (r : Nat) (A : Term)
  → Valid Γ ν c → Valid (E.extend Γ (read ν A)) (lift ν) (extend c r A)
valid-lift Γ ν c r A v = valid-rename (λ i → refl) c ν v ,
  subst (E.Typing (E.extend Γ (read ν A)) (R.var fzero)) (Raw.read-rename fsuc ν A) (E.free fzero)

universe : (c : Context) (i : Nat) → Sorted c zero (Raw.universe i)
universe c i Γ ν v = E.universe i
product : ∀ {c a b A B} → Sorted c a A → Sorted (extend c a A) b B
  → Sorted c (max (suc a) b) (Raw.product A B)
product {c} {a} {A = A} hA hB Γ ν v = E.product (hA Γ ν v)
  (hB (E.extend Γ (read ν A)) (lift ν) (valid-lift Γ ν c a A v))
function : ∀ {c a A B t} → Sorted c a A → Typed (extend c a A) t B
  → Typed c (Raw.function A t) (Raw.product A B)
function {c} {a} {A} hA ht Γ ν v = E.function (hA Γ ν v)
  (ht (E.extend Γ (read ν A)) (lift ν) (valid-lift Γ ν c a A v))
application : ∀ {c A B f x} → Typed c f (Raw.product A B) → Typed c x A
  → Typed c (Raw.application f x) (Raw.replace (Raw.single x) B)
application {B = B} {f = f} {x = x} hf hx Γ ν v = subst (E.Typing Γ (R.app (read ν f) (read ν x)))
  (sym (Raw.read-single ν B x)) (E.application (hf Γ ν v) (hx Γ ν v))
conversion : ∀ {c r t A B} → Typed c t A → Sorted c r B → Equal c A B → Typed c t B
conversion p q e Γ ν v = E.conversion (p Γ ν v) (q Γ ν v) (e Γ ν v)

entries : Context → A.Terms
entries empty = A.nil
entries (extend c r A) = A.cons A (entries c)

at-map : (f : Term → Term) → f (Raw.universe zero) ≡ Raw.universe zero
  → (ts : A.Terms) (i : Nat) → Lists.at (Lists.map f ts) i ≡ f (Lists.at ts i)
at-map f e A.nil i = sym e
at-map f e (A.cons t ts) zero = refl
at-map f e (A.cons t ts) (suc i) = at-map f e ts i

identity-read : (c : Context) (Γ : E.Context n) (ν : Environment n) → Valid Γ ν c
  → (i : Nat) → read ν (Lists.at (Lists.identity (entries c)) i) ≡ ν i
identity-read empty Γ ν v i = sym (v i)
identity-read (extend c r A) Γ ν (v , h) zero = refl
identity-read (extend c r A) Γ ν (v , h) (suc i) =
  cong (read ν) (at-map (Raw.rename suc) refl (Lists.identity (entries c)) i)
  ∙ Raw.read-renaming ν suc (Lists.at (Lists.identity (entries c)) i)
  ∙ identity-read c Γ (λ j → ν (suc j)) v i

Sub : Context → Context → (Nat → Term) → Set
Sub c d σ = ∀ {n} (Γ : E.Context n) (ν : Environment n) → Valid Γ ν c
  → Valid Γ (λ i → read ν (σ i)) d

identity : (c : Context) → Sub c c (Lists.at (Lists.identity (entries c)))
identity c Γ ν v = valid-cong Γ ν _ (λ i → sym (identity-read c Γ ν v i)) c v
empty-sub : (c : Context) → Sub c empty (λ i → Raw.universe zero)
empty-sub c Γ ν v i = refl
composition : ∀ {c d e σ τ} → Sub c d σ → Sub d e τ
  → Sub c e (λ i → Raw.replace σ (τ i))
composition {e = e} {σ = σ} {τ = τ} h k Γ ν v =
  valid-cong Γ _ _ (λ i → sym (Raw.read-replacement ν σ (τ i))) e
    (k Γ (λ i → read ν (σ i)) (h Γ ν v))
sorted-action : ∀ {c d σ r A} → Sub c d σ → Sorted d r A → Sorted c r (Raw.replace σ A)
sorted-action {σ = σ} {A = A} h p Γ ν v = subst (λ t → E.Typing Γ t _) (sym (Raw.read-replacement ν σ A))
  (p Γ (λ i → read ν (σ i)) (h Γ ν v))
typed-action : ∀ {c d σ t A} → Sub c d σ → Typed d t A → Typed c (Raw.replace σ t) (Raw.replace σ A)
typed-action {σ = σ} {t = t} {A = A} h p Γ ν v = subst2 (E.Typing Γ)
  (sym (Raw.read-replacement ν σ t)) (sym (Raw.read-replacement ν σ A))
  (p Γ (λ i → read ν (σ i)) (h Γ ν v))

identity-action : (c : Context) (t : Term)
  → Equal c (Raw.replace (Lists.at (Lists.identity (entries c))) t) t
identity-action c t Γ ν v = subst (λ u → E.Equal u (read ν t))
  (sym (Raw.read-replacement ν _ t ∙ Raw.read-cong _ ν (identity-read c Γ ν v) t)) E.reflexivity

-- Context equality is dependent on the actual tail environment. Equality of
-- malformed open declarations is required only at those valid environments.
data Declarations : Context → Context → Set where
  empty : Declarations empty empty
  extend : ∀ {c d r A B} → Declarations c d → Equal c A B
    → Declarations (extend c r A) (extend d r B)

valid-forward : ∀ {c d} → Declarations c d → Good d
  → (Γ : E.Context n) (ν : Environment n) → Valid Γ ν c → Valid Γ ν d
valid-forward empty g Γ ν v = v
valid-forward (extend {r = r} {A = A} {B = B} e q) (g , hB) Γ ν (v , p) =
  let w = valid-forward e g Γ (λ i → ν (suc i)) v
  in w , E.conversion p (hB Γ (λ i → ν (suc i)) w) (q Γ (λ i → ν (suc i)) v)

declarations-refl : (c : Context) → Declarations c c
declarations-refl empty = empty
declarations-refl (extend c r A) = extend (declarations-refl c) (λ Γ ν v → E.reflexivity)

declarations-sym : ∀ {c d} → Good c → Good d → Declarations c d → Declarations d c
declarations-sym gc gd empty = empty
declarations-sym (gc , hA) (gd , hB) (extend {c = c} {d} {A = A} {B = B} e q) =
  let k = declarations-sym gc gd e
  in extend k (λ Γ ν v → E.symmetry (q Γ ν (valid-forward k gc Γ ν v)))

open import Cubical.Data.Empty using (⊥) renaming (elim to ⊥-elim)
DeclarationView : Context → Context → Set
DeclarationView empty empty = Unit
DeclarationView empty (extend d r B) = ⊥
DeclarationView (extend c r A) empty = ⊥
DeclarationView (extend c r A) (extend d s B) = (r ≡ s) × Declarations c d × Equal c A B

declaration-view : ∀ {c d} → Declarations c d → DeclarationView c d
declaration-view empty = tt
declaration-view (extend p q) = refl , p , q
from-view : (c d : Context) → DeclarationView c d → Declarations c d
from-view empty empty v = empty
from-view empty (extend d s B) v = ⊥-elim v
from-view (extend c r A) empty v = ⊥-elim v
from-view (extend c r A) (extend d s B) (p , e , q) =
  subst (λ k → Declarations (extend c r A) (extend d k B)) p (extend e q)

declarations-compose : (c d e : Context) → Good d → Declarations c d → Declarations d e → Declarations c e
declarations-compose empty empty empty gd p q = empty
declarations-compose empty empty (extend e t C) gd p q = ⊥-elim (declaration-view q)
declarations-compose empty (extend d s B) e gd p q = ⊥-elim (declaration-view p)
declarations-compose (extend c r A) empty e gd p q = ⊥-elim (declaration-view p)
declarations-compose (extend c r A) (extend d s B) empty gd p q = ⊥-elim (declaration-view q)
declarations-compose (extend c r A) (extend d s B) (extend e t C) (gd , hB) p q =
  let l = declaration-view p; k = declaration-view q
  in from-view (extend c r A) (extend e t C)
    (fst l ∙ fst k , declarations-compose c d e gd (fst (snd l)) (fst (snd k)) ,
      λ Γ ν v → E.transitivity (snd (snd l) Γ ν v)
        (snd (snd k) Γ ν (valid-forward (fst (snd l)) gd Γ ν v)))

record ContextEq (c d : Context) : Set where
  constructor context-equality
  field
    left : Good c
    right : Good d
    declarations : Declarations c d
context-refl : ∀ {c} → Good c → ContextEq c c
context-refl {c} g = context-equality g g (declarations-refl c)
context-sym : ∀ {c d} → ContextEq c d → ContextEq d c
context-sym (context-equality g h e) = context-equality h g (declarations-sym g h e)
context-trans : ∀ {c d e} → ContextEq c d → ContextEq d e → ContextEq c e
context-trans {c} {d} {e} (context-equality g h p) (context-equality _ k q) =
  context-equality g k (declarations-compose c d e h p q)

valid-context : ∀ {c d} → ContextEq c d → (Γ : E.Context n) (ν : Environment n) → Valid Γ ν c → Valid Γ ν d
valid-context e = valid-forward (ContextEq.declarations e) (ContextEq.right e)
sorted-context : ∀ {c d r A} → ContextEq c d → Sorted c r A → Sorted d r A
sorted-context e p Γ ν v = p Γ ν (valid-context (context-sym e) Γ ν v)
typed-context : ∀ {c d t A} → ContextEq c d → Typed c t A → Typed d t A
typed-context e p Γ ν v = p Γ ν (valid-context (context-sym e) Γ ν v)
equal-context : ∀ {c d t u} → ContextEq c d → Equal c t u → Equal d t u
equal-context e p Γ ν v = p Γ ν (valid-context (context-sym e) Γ ν v)

scope : Context → Nat
scope empty = zero
scope (extend c r A) = suc (scope c)
under : (c : Context) → E.Context (scope c)
under empty = E.empty
under (extend c r A) = E.extend (under c) (read (Raw.canonical (scope c)) A)
canonical-valid : (c : Context) → Valid (under c) (Raw.canonical (scope c)) c
canonical-valid empty i = refl
canonical-valid (extend c r A) = valid-rename (λ i → refl) c (Raw.canonical (scope c)) (canonical-valid c) ,
  subst (E.Typing (under (extend c r A)) (R.var fzero))
    (Raw.read-rename fsuc (Raw.canonical (scope c)) A) (E.free fzero)
wellformed : (c : Context) → Good c → E.WellFormed (under c)
wellformed empty g = E.empty
wellformed (extend c r A) (g , p) = E.extend (wellformed c g) (p (under c) (Raw.canonical (scope c)) (canonical-valid c))

read-equal : (ν μ : Environment n) → (∀ i → E.Equal (ν i) (μ i))
  → (t : Term) → E.Equal (read ν t) (read μ t)
read-equal ν μ e (Raw.universe r) = E.reflexivity
read-equal ν μ e (Raw.free i) = e i
read-equal ν μ e (Raw.product A B) = Equality.product (read-equal ν μ e A)
  (read-equal (lift ν) (lift μ) (λ { zero → E.reflexivity ; (suc i) → Action.equality-rename fsuc (e i) }) B)
read-equal ν μ e (Raw.function A t) = Equality.function (read-equal ν μ e A)
  (read-equal (lift ν) (lift μ) (λ { zero → E.reflexivity ; (suc i) → Action.equality-rename fsuc (e i) }) t)
read-equal ν μ e (Raw.application f x) = Equality.application (read-equal ν μ e f) (read-equal ν μ e x)

weak-images : Context → A.Terms
weak-images c = Lists.map (Raw.rename suc) (Lists.identity (entries c))
weak-read : (c : Context) (r : Nat) (A : Term) (Γ : E.Context n) (ν : Environment n)
  → Valid Γ ν (extend c r A) → (i : Nat) → read ν (Lists.at (weak-images c) i) ≡ ν (suc i)
weak-read c r A Γ ν v i = cong (read ν) (at-map (Raw.rename suc) refl (Lists.identity (entries c)) i)
  ∙ Raw.read-renaming ν suc (Lists.at (Lists.identity (entries c)) i)
  ∙ identity-read c Γ (λ j → ν (suc j)) (fst v) i
weakening : (c : Context) (r : Nat) (A : Term) → Sub (extend c r A) c (Lists.at (weak-images c))
weakening c r A Γ ν v = valid-cong Γ (λ i → ν (suc i)) _ (λ i → sym (weak-read c r A Γ ν v i)) c (fst v)
newest : (c : Context) (r : Nat) (A : Term)
  → Typed (extend c r A) (Raw.free zero) (Raw.replace (Lists.at (weak-images c)) A)
newest c r A Γ ν v = subst (E.Typing Γ (ν zero))
  (sym (Raw.read-replacement ν _ A ∙ Raw.read-cong _ (λ i → ν (suc i)) (weak-read c r A Γ ν v) A)) (snd v)

pair-map : Term → (Nat → Term) → Nat → Term
pair-map t σ zero = t
pair-map t σ (suc i) = σ i
pair : ∀ {c d r A σ t} → Sub c d σ → Typed c t (Raw.replace σ A)
  → Sub c (extend d r A) (pair-map t σ)
pair {A = A} {σ = σ} {t = t} h p Γ ν v = h Γ ν v ,
  subst (E.Typing Γ (read ν t)) (Raw.read-replacement ν σ A) (p Γ ν v)

sub-cong : ∀ {c d} (σ τ : Nat → Term) → (∀ i → σ i ≡ τ i) → Sub c d σ → Sub c d τ
sub-cong {d = d} σ τ p h Γ ν v = valid-cong Γ _ _ (λ i → cong (read ν) (p i)) d (h Γ ν v)
list-composition : ∀ {c d e} (σ τ : A.Terms) → Sub c d (Lists.at σ) → Sub d e (Lists.at τ)
  → Sub c e (Lists.at (Lists.map (Raw.replace (Lists.at σ)) τ))
list-composition σ τ h k = sub-cong _ _ (λ i → sym (at-map (Raw.replace (Lists.at σ)) refl τ i)) (composition {σ = Lists.at σ} {τ = Lists.at τ} h k)
sub-context : ∀ {c c′ d d′ σ} → ContextEq c c′ → ContextEq d d′ → Sub c d σ → Sub c′ d′ σ
sub-context p q h Γ ν v = valid-context q Γ _ (h Γ ν (valid-context (context-sym p) Γ ν v))

singleton-images : Context → Term → A.Terms
singleton-images c t = A.cons t (Lists.identity (entries c))
singleton-read : (c : Context) (Γ : E.Context n) (ν : Environment n) → Valid Γ ν c
  → (x : Term) (i : Nat) → read ν (Lists.at (singleton-images c x) i) ≡ read ν (Raw.single x i)
singleton-read c Γ ν v x zero = refl
singleton-read c Γ ν v x (suc i) = identity-read c Γ ν v i

application-finite : ∀ {c A B f x} → Typed c f (Raw.product A B) → Typed c x A
  → Typed c (Raw.application f x) (Raw.replace (Lists.at (singleton-images c x)) B)
application-finite {c} {A} {B} {f} {x} hf hx Γ ν v =
  subst (E.Typing Γ (R.app (read ν f) (read ν x)))
    (sym (Raw.read-replacement ν _ B ∙ Raw.read-cong _ _ (singleton-read c Γ ν v x) B
      ∙ sym (Raw.read-replacement ν (Raw.single x) B)))
    (application {c = c} {A = A} {B = B} {f = f} {x = x} hf hx Γ ν v)

identity-value : (c : Context) (t : Term) (Γ : E.Context n) (ν : Environment n) → Valid Γ ν c
  → read ν (Raw.replace (Lists.at (Lists.identity (entries c))) t) ≡ read ν t
identity-value c t Γ ν v = Raw.read-replacement ν _ t ∙ Raw.read-cong _ ν (identity-read c Γ ν v) t
