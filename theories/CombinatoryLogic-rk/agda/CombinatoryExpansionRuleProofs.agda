{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryExpansionRuleProofs where

-- Structural compilation of every independent expansion certificate into
-- the actual finite first-order rule table. The binder operations below are
-- finite DATA programs with proved rule derivations, never handler oracles.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as Raw
import CatalogueStages as St
import CombinatoryExpansionTyping as C
import CombinatoryExpansionRules as S
import CombinatoryHeadRules as H
import CombinatoryHeadRuleProofs as HP
import CombinatoryDataTree as D
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; one; two)
open import CombinatoryReadbackRules using (three)
private variable m n : Nat

term : C.Shape n → D.Tree
term (Raw.U r) = D.tag 0 (D.field1 (D.number r))
term (Raw.var i) = D.tag 2 (D.field1 (D.number (St.index i)))
term (Raw.app f x) = D.tag 3 (D.field2 (term f) (term x))
term (Raw.lam A t) = D.tag 4 (D.field2 (term A) (term t))
term (Raw.pi A B) = D.tag 5 (D.field2 (term A) (term B))

context : C.Context n → D.Tree
context C.empty = D.leaf
context (C.extend Γ A) = D.node (term A) (context Γ)
images : C.Images n m → D.Tree
images C.nil = D.leaf
images (C.cons t σ) = D.node (term t) (images σ)

data Renaming : Nat → Nat → Set where
  shift : Renaming n (suc n)
  lift : Renaming m n → Renaming (suc m) (suc n)
ren : Renaming m n → Fin m → Fin n
ren shift = fsuc
ren (lift ρ) = Raw.liftRenaming (ren ρ)
ren-code : Renaming m n → D.Tree
ren-code shift = D.tag 0 D.leaf
ren-code (lift ρ) = D.tag 1 (D.field1 (ren-code ρ))

data Substitution : Nat → Nat → Set where
  single : C.Shape n → Substitution (suc n) n
  lift : Substitution m n → Substitution (suc m) (suc n)
  tuple : C.Images n m → Substitution m n
sub : Substitution m n → Fin m → C.Shape n
sub (single x) = Raw.single x
sub (lift σ) = Raw.liftSubstitution (sub σ)
sub (tuple σ) = C.at σ
substitution : Substitution m n → D.Tree
substitution (single x) = D.tag 0 (D.field1 (term x))
substitution (lift σ) = D.tag 1 (D.field1 (substitution σ))
substitution (tuple σ) = D.tag 2 (D.field1 (images σ))

ren-lookup renamed sub-lookup replaced context-lookup typed typed-sub : D.Tree → D.Tree → D.Tree → D.Tree
ren-lookup e i j = D.tag 16 (D.field3 e i j)
renamed e t u = D.tag 17 (D.field3 e t u)
sub-lookup e i t = D.tag 18 (D.field3 e i t)
replaced e t u = D.tag 19 (D.field3 e t u)
context-lookup g i t = D.tag 20 (D.field3 g i t)
typed g t a = D.tag 23 (D.field3 g t a)
typed-sub g d e = D.tag 25 (D.field3 g d e)
step equal : D.Tree → D.Tree → D.Tree
step t u = D.tag 21 (D.field2 t u)
equal t u = D.tag 22 (D.field2 t u)
wellformed : D.Tree → D.Tree
wellformed g = D.tag 24 (D.field1 g)

ren-lookup-proof : (ρ : Renaming m n) (i : Fin m)
  → R.Derivation S.rules (ren-lookup (ren-code ρ) (D.number (St.index i)) (D.number (St.index (ren ρ i))))
ren-lookup-proof shift i = S.run-ren-shift (lookup (D.number (St.index i) ∷ [])) (λ ())
ren-lookup-proof (lift ρ) i = St.fin-cases
  (λ i → R.Derivation S.rules (ren-lookup (ren-code (lift ρ)) (D.number (St.index i)) (D.number (St.index (ren (lift ρ) i))))) i
  (S.run-ren-zero (lookup (ren-code ρ ∷ [])) (λ ()))
  (λ j → S.run-ren-next (lookup (ren-code ρ ∷ D.number (St.index j) ∷ D.number (St.index (ren ρ j)) ∷ []))
    (one (ren-lookup-proof ρ j)))

rename-proof : (ρ : Renaming m n) (t : C.Shape m)
  → R.Derivation S.rules (renamed (ren-code ρ) (term t) (term (Raw.rename (ren ρ) t)))
rename-proof ρ (Raw.U r) = S.run-rename-universe (lookup (ren-code ρ ∷ D.number r ∷ [])) (λ ())
rename-proof ρ (Raw.var i) = S.run-rename-variable
  (lookup (ren-code ρ ∷ D.number (St.index i) ∷ D.number (St.index (ren ρ i)) ∷ [])) (one (ren-lookup-proof ρ i))
rename-proof ρ (Raw.app f x) = S.run-rename-application
  (lookup (ren-code ρ ∷ term f ∷ term (Raw.rename (ren ρ) f) ∷ term x ∷ term (Raw.rename (ren ρ) x) ∷ []))
  (two (rename-proof ρ f) (rename-proof ρ x))
rename-proof ρ (Raw.lam A t) = S.run-rename-function
  (lookup (ren-code ρ ∷ term A ∷ term (Raw.rename (ren ρ) A) ∷ term t ∷ term (Raw.rename (ren (lift ρ)) t) ∷ []))
  (two (rename-proof ρ A) (rename-proof (lift ρ) t))
rename-proof ρ (Raw.pi A B) = S.run-rename-product
  (lookup (ren-code ρ ∷ term A ∷ term (Raw.rename (ren ρ) A) ∷ term B ∷ term (Raw.rename (ren (lift ρ)) B) ∷ []))
  (two (rename-proof ρ A) (rename-proof (lift ρ) B))

tuple-lookup-proof : (σ : C.Images n m) (i : Fin m)
  → R.Derivation S.rules (sub-lookup (substitution (tuple σ)) (D.number (St.index i)) (term (C.at σ i)))
tuple-lookup-proof C.nil ()
tuple-lookup-proof (C.cons t σ) i = St.fin-cases
  (λ i → R.Derivation S.rules (sub-lookup (substitution (tuple (C.cons t σ))) (D.number (St.index i)) (term (C.at (C.cons t σ) i)))) i
  (S.run-tuple-zero (lookup (term t ∷ images σ ∷ [])) (λ ()))
  (λ j → S.run-tuple-next (lookup (term t ∷ images σ ∷ D.number (St.index j) ∷ term (C.at σ j) ∷ []))
    (one (tuple-lookup-proof σ j)))

sub-lookup-proof : (σ : Substitution m n) (i : Fin m)
  → R.Derivation S.rules (sub-lookup (substitution σ) (D.number (St.index i)) (term (sub σ i)))
sub-lookup-proof (tuple σ) i = tuple-lookup-proof σ i
sub-lookup-proof (single x) i = St.fin-cases
  (λ i → R.Derivation S.rules (sub-lookup (substitution (single x)) (D.number (St.index i)) (term (sub (single x) i)))) i
  (S.run-single-zero (lookup (term x ∷ [])) (λ ()))
  (λ j → S.run-single-next (lookup (term x ∷ D.number (St.index j) ∷ [])) (λ ()))
sub-lookup-proof (lift σ) i = St.fin-cases
  (λ i → R.Derivation S.rules (sub-lookup (substitution (lift σ)) (D.number (St.index i)) (term (sub (lift σ) i)))) i
  (S.run-lift-zero (lookup (substitution σ ∷ [])) (λ ()))
  (λ j → S.run-lift-next (lookup (substitution σ ∷ D.number (St.index j) ∷ term (sub σ j) ∷ term (Raw.shift (sub σ j)) ∷ []))
    (two (sub-lookup-proof σ j) (rename-proof shift (sub σ j))))

replace-proof : (σ : Substitution m n) (t : C.Shape m)
  → R.Derivation S.rules (replaced (substitution σ) (term t) (term (Raw.replace (sub σ) t)))
replace-proof σ (Raw.U r) = S.run-replace-universe (lookup (substitution σ ∷ D.number r ∷ [])) (λ ())
replace-proof σ (Raw.var i) = S.run-replace-variable
  (lookup (substitution σ ∷ D.number (St.index i) ∷ term (sub σ i) ∷ [])) (one (sub-lookup-proof σ i))
replace-proof σ (Raw.app f x) = S.run-replace-application
  (lookup (substitution σ ∷ term f ∷ term (Raw.replace (sub σ) f) ∷ term x ∷ term (Raw.replace (sub σ) x) ∷ []))
  (two (replace-proof σ f) (replace-proof σ x))
replace-proof σ (Raw.lam A t) = S.run-replace-function
  (lookup (substitution σ ∷ term A ∷ term (Raw.replace (sub σ) A) ∷ term t ∷ term (Raw.replace (sub (lift σ)) t) ∷ []))
  (two (replace-proof σ A) (replace-proof (lift σ) t))
replace-proof σ (Raw.pi A B) = S.run-replace-product
  (lookup (substitution σ ∷ term A ∷ term (Raw.replace (sub σ) A) ∷ term B ∷ term (Raw.replace (sub (lift σ)) B) ∷ []))
  (two (replace-proof σ A) (replace-proof (lift σ) B))

context-proof : (Γ : C.Context n) (i : Fin n)
  → R.Derivation S.rules (context-lookup (context Γ) (D.number (St.index i)) (term (C.lookup Γ i)))
context-proof C.empty ()
context-proof (C.extend Γ A) i = St.fin-cases
  (λ i → R.Derivation S.rules (context-lookup (context (C.extend Γ A)) (D.number (St.index i)) (term (C.lookup (C.extend Γ A) i)))) i
  (S.run-context-zero (lookup (context Γ ∷ term A ∷ term (Raw.shift A) ∷ [])) (one (rename-proof shift A)))
  (λ j → S.run-context-next (lookup (context Γ ∷ term A ∷ D.number (St.index j) ∷ term (C.lookup Γ j) ∷ term (Raw.shift (C.lookup Γ j)) ∷ []))
    (two (context-proof Γ j) (rename-proof shift (C.lookup Γ j))))

step-proof : {t u : C.Shape n} → Raw.Step t u → R.Derivation S.rules (step (term t) (term u))
step-proof (Raw.beta {A} {b} {u}) = S.run-beta
  (lookup (term A ∷ term b ∷ term u ∷ term (Raw.substitute b u) ∷ [])) (one (replace-proof (single u) b))
step-proof (Raw.pi-left {A} {A′} {B} p) = S.run-step-product-left
  (lookup (term A ∷ term A′ ∷ term B ∷ [])) (one (step-proof p))
step-proof (Raw.pi-right {A} {B} {B′} p) = S.run-step-product-right
  (lookup (term A ∷ term B ∷ term B′ ∷ [])) (one (step-proof p))
step-proof (Raw.lam-left {A} {A′} {b} p) = S.run-step-function-left
  (lookup (term A ∷ term A′ ∷ term b ∷ [])) (one (step-proof p))
step-proof (Raw.lam-right {A} {b} {b′} p) = S.run-step-function-right
  (lookup (term A ∷ term b ∷ term b′ ∷ [])) (one (step-proof p))
step-proof (Raw.app-left {f} {f′} {u} p) = S.run-step-app-left
  (lookup (term f ∷ term f′ ∷ term u ∷ [])) (one (step-proof p))
step-proof (Raw.app-right {f} {u} {u′} p) = S.run-step-app-right
  (lookup (term f ∷ term u ∷ term u′ ∷ [])) (one (step-proof p))

equal-proof : {t u : C.Shape n} → C.Equal t u → R.Derivation S.rules (equal (term t) (term u))
equal-proof (C.reflexivity {t}) = S.run-equal-refl (lookup (term t ∷ [])) (λ ())
equal-proof {t = t} {u} (C.step p) = S.run-equal-step (lookup (term t ∷ term u ∷ [])) (one (step-proof p))
equal-proof (C.symmetry {t} {u} p) = S.run-equal-sym (lookup (term t ∷ term u ∷ [])) (one (equal-proof p))
equal-proof (C.transitivity {t} {u} {v} p q) = S.run-equal-trans
  (lookup (term t ∷ term u ∷ term v ∷ [])) (two (equal-proof p) (equal-proof q))

maximum-proof : (a b : Nat) → R.Derivation S.rules
  (H.maximum-judgment (D.number a) (D.number b) (D.number (max a b)))
maximum-proof a b = Extension.extend H.schemas S.new-schemas (HP.maximum a b)

typing-proof : {Γ : C.Context n} {t A : C.Shape n}
  → C.Typing Γ t A → R.Derivation S.rules (typed (context Γ) (term t) (term A))
typing-proof {Γ = Γ} (C.universe i) = S.run-typing-universe (lookup (context Γ ∷ D.number i ∷ [])) (λ ())
typing-proof {Γ = Γ} (C.product {A} {B} {a} {b} p q) = S.run-typing-product
  (lookup (context Γ ∷ term A ∷ term B ∷ D.number a ∷ D.number b ∷ D.number (max (suc a) b) ∷ []))
  (three (typing-proof p) (typing-proof q) (maximum-proof (suc a) b))
typing-proof {Γ = Γ} (C.free i) = S.run-typing-free
  (lookup (context Γ ∷ D.number (St.index i) ∷ term (C.lookup Γ i) ∷ [])) (one (context-proof Γ i))
typing-proof {Γ = Γ} (C.function {A} {t} {B} {a} p q) = S.run-typing-function
  (lookup (context Γ ∷ term A ∷ term t ∷ term B ∷ D.number a ∷ [])) (two (typing-proof p) (typing-proof q))
typing-proof {Γ = Γ} (C.application {f} {x} {A} {B} p q) = S.run-typing-application
  (lookup (context Γ ∷ term f ∷ term x ∷ term A ∷ term B ∷ term (Raw.substitute B x) ∷ []))
  (three (typing-proof p) (typing-proof q) (replace-proof (single x) B))
typing-proof {Γ = Γ} (C.conversion {t} {A} {B} {r} p q e) = S.run-typing-conversion
  (lookup (context Γ ∷ term t ∷ term A ∷ term B ∷ D.number r ∷ []))
  (three (typing-proof p) (typing-proof q) (equal-proof e))

wellformed-proof : {Γ : C.Context n} → C.WellFormed Γ → R.Derivation S.rules (wellformed (context Γ))
wellformed-proof C.empty = S.run-wellformed-empty (λ ()) (λ ())
wellformed-proof (C.extend {Γ = Γ} {A} {r} p q) = S.run-wellformed-extend
  (lookup (context Γ ∷ term A ∷ D.number r ∷ [])) (two (wellformed-proof p) (typing-proof q))

substitution-proof : {Γ : C.Context n} {Δ : C.Context m} {σ : C.Images n m}
  → C.Substitution Γ Δ σ → R.Derivation S.rules (typed-sub (context Γ) (context Δ) (images σ))
substitution-proof {Γ = Γ} C.nil = S.run-substitution-empty (lookup (context Γ ∷ [])) (λ ())
substitution-proof {Γ = Γ} (C.cons {Δ = Δ} {A} {σ} {t} p q) = S.run-substitution-extend
  (lookup (context Γ ∷ context Δ ∷ images σ ∷ term A ∷ term t ∷ term (Raw.replace (C.at σ) A) ∷ []))
  (three (substitution-proof p) (replace-proof (tuple σ) A) (typing-proof q))
