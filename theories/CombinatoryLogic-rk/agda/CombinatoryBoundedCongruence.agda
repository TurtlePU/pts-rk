{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBoundedCongruence where

-- The fourteen congruence/context rows28--41 of the finite delayed table.
-- Premise certificates produce actual independent six-rule judgments;
-- arbitrary raw fields are interpreted in bounded total environments.
open import PTSPrelude
import CombinatoryExpansionTyping as E
import CombinatoryExpansionEquality as Equality
import CombinatoryRawExpansionData as R
import CombinatoryRawAnnotatedData as A
import CombinatoryRawDelayedData as L
import CombinatoryBoundedContexts as B
import CombinatoryBoundedAlgebra as M
private variable n : Nat

path-equal : {t u : E.Shape n} → t ≡ u → E.Equal t u
path-equal {t = t} p = subst (E.Equal t) p E.reflexivity

context-extension : ∀ {c d r A C} → B.ContextEq c d → M.TypeEq c r A r C → M.Form d r C
  → B.ContextEq (B.extend c r A) (B.extend d r C)
context-extension e p q = B.context-equality (fst p) q (B.extend (B.ContextEq.declarations e) (snd (snd p)))

product : ∀ {c a b A F C D} → M.TypeEq c a A a F → M.TypeEq (B.extend c a A) b C b D
  → M.Form (B.extend c a F) b D
  → M.TypeEq c (max (suc a) b) (R.product A C) (max (suc a) b) (R.product F D)
product {c} {a} {b} {A} {F} {C} {D} p q hd =
  M.product {c = c} {a = a} {b = b} {A = A} {C = C} (fst p) (fst q) ,
  M.product {c = c} {a = a} {b = b} {A = F} {C = D} (fst (snd p)) hd ,
  λ Γ ν v → Equality.product (snd (snd p) Γ ν v)
    (snd (snd q) (E.extend Γ (R.read ν A)) (R.lift ν) (B.valid-lift Γ ν c a A v))

decode : ∀ {c r t u} → M.TermEq c t zero (R.universe r) u zero (R.universe r) → M.TypeEq c r t r u
decode {c} {r} {t} {u} e = M.decode {c = c} {r = r} {t = t} (fst e) ,
  M.decode {c = c} {r = r} {t = u} (fst (snd e)) , snd (snd e)

replace-equal : ∀ {c d t u σ τ} → B.Equal d t u → M.Sub c d σ → M.Sub c d τ → M.SubEqual c σ τ
  → B.Equal c (R.replace (L.at σ) t) (R.replace (L.at τ) u)
replace-equal {c} {d} {t} {u} {σ} {τ} e h k eq Γ ν v =
  E.transitivity (path-equal (R.read-replacement ν (L.at σ) t))
    (E.transitivity (e Γ (λ i → R.read ν (L.at σ i)) (snd (snd h) Γ ν v))
      (E.transitivity (B.read-equal _ _ (eq Γ ν v) u)
        (path-equal (sym (R.read-replacement ν (L.at τ) u)))))

type-action : ∀ {c d a b A C σ τ} → M.TypeEq d a A b C → M.SubEq c d σ τ
  → M.TypeEq c a (R.replace (L.at σ) A) b (R.replace (L.at τ) C)
type-action {c} {d} {a} {b} {A} {C} {σ} {τ} e h =
  M.type-action {c = c} {d = d} {r = a} {A = A} {σ = σ} (fst e) (fst h) ,
  M.type-action {c = c} {d = d} {r = b} {A = C} {σ = τ} (fst (snd e)) (fst (snd h)) ,
  replace-equal {c = c} {d = d} {t = A} {u = C} {σ = σ} {τ = τ} (snd (snd e)) (fst h) (fst (snd h)) (snd (snd h))

term-action : ∀ {c d t u a b A C σ τ} → M.TermEq d t a A u b C → M.SubEq c d σ τ
  → M.TermEq c (R.replace (L.at σ) t) a (R.replace (L.at σ) A)
      (R.replace (L.at τ) u) b (R.replace (L.at τ) C)
term-action {c} {d} {t} {u} {a} {b} {A} {C} {σ} {τ} e h =
  M.term-action {c = c} {d = d} {r = a} {t = t} {A = A} {σ = σ} (fst e) (fst h) ,
  M.term-action {c = c} {d = d} {r = b} {t = u} {A = C} {σ = τ} (fst (snd e)) (fst (snd h)) ,
  replace-equal {c = c} {d = d} {t = t} {u = u} {σ = σ} {τ = τ} (snd (snd e)) (fst h) (fst (snd h)) (snd (snd h))

application : ∀ {c a b A F C D f g x y} → M.TypeEq c a A a F
  → M.TypeEq (B.extend c a A) b C b D → M.Form (B.extend c a F) b D
  → M.TermEq c f (max (suc a) b) (R.product A C) g (max (suc a) b) (R.product F D)
  → M.TermEq c x a A y a F
  → M.TermEq c (R.application f x) b (R.replace (L.at (M.singleton c x)) C)
      (R.application g y) b (R.replace (L.at (M.singleton c y)) D)
application {c} {a} {b} {A} {F} {C} {D} {f} {g} {x} {y} p q hd hf hx =
  M.application {c = c} {a = a} {b = b} {A = A} {C = C} {f = f} {x = x}
    (fst p) (fst q) (fst hf) (fst hx) ,
  M.application {c = c} {a = a} {b = b} {A = F} {C = D} {f = g} {x = y}
    (fst (snd p)) hd (fst (snd hf)) (fst (snd hx)) ,
  λ Γ ν v → Equality.application (snd (snd hf) Γ ν v) (snd (snd hx) Γ ν v)

composition : ∀ {c d e σ τ μ ξ} → M.SubEq c d σ τ → M.SubEq d e μ ξ
  → M.SubEq c e (M.compose σ μ) (M.compose τ ξ)
composition {c} {d} {e} {σ} {τ} {μ} {ξ} p q =
  M.composition {c = c} {d = d} {e = e} {σ = σ} {τ = μ} (fst p) (fst q) ,
  M.composition {c = c} {d = d} {e = e} {σ = τ} {τ = ξ} (fst (snd p)) (fst (snd q)) ,
  λ Γ ν v i → E.transitivity (path-equal (cong (R.read ν) (B.at-map (R.replace (L.at σ)) refl μ i)
      ∙ R.read-replacement ν (L.at σ) (L.at μ i)))
    (E.transitivity (snd (snd q) Γ (λ j → R.read ν (L.at σ j)) (snd (snd (fst p)) Γ ν v) i)
      (E.transitivity (B.read-equal _ _ (snd (snd p) Γ ν v) (L.at ξ i))
        (path-equal (sym (cong (R.read ν) (B.at-map (R.replace (L.at τ)) refl ξ i)
          ∙ R.read-replacement ν (L.at τ) (L.at ξ i))))))

pair : ∀ {c d a A C σ τ x y} → M.TypeEq d a A a C → M.SubEq c d σ τ
  → M.TermEq c x a (R.replace (L.at σ) A) y a (R.replace (L.at τ) C)
  → M.SubEq c (B.extend d a A) (A.cons x σ) (A.cons y τ)
pair {c} {d} {a} {A} {C} {σ} {τ} {x} {y} p h e =
  M.pair {c = c} {d = d} {r = a} {A = A} {σ = σ} {t = x} (fst h) (fst p) (fst e) ,
  M.sub-context {c = c} {c′ = c} {d = B.extend d a C} {d′ = B.extend d a A} {σ = A.cons y τ}
    (B.context-refl (fst (fst h)))
    (B.context-sym (context-extension (B.context-refl (fst (fst p))) p (fst (snd p))))
    (M.pair {c = c} {d = d} {r = a} {A = C} {σ = τ} {t = y} (fst (snd h)) (fst (snd p)) (fst (snd e))) ,
  λ Γ ν v → λ { zero → snd (snd e) Γ ν v ; (suc i) → snd (snd h) Γ ν v i }

weakening : ∀ {c r A C} → M.TypeEq c r A r C → M.SubEq (B.extend c r A) c (M.weak c) (M.weak c)
weakening {c} {r} {A} {C} p = M.weakening {c = c} {r = r} {A = A} (fst p) ,
  M.weakening {c = c} {r = r} {A = A} (fst p) , λ Γ ν v i → E.reflexivity

identity-context : ∀ {c d} → B.ContextEq c d → M.SubEq c c (M.id c) (M.id d)
identity-context {c} {d} e = M.identity c (B.ContextEq.left e) ,
  M.sub-context {c = d} {c′ = c} {d = d} {d′ = c} {σ = M.id d}
    (B.context-sym e) (B.context-sym e) (M.identity d (B.ContextEq.right e)) ,
  λ Γ ν v i → path-equal (B.identity-read c Γ ν v i ∙
    sym (B.identity-read d Γ ν (B.valid-context e Γ ν v) i))

empty-context : ∀ {c d} → B.ContextEq c d → M.SubEq c B.empty A.nil A.nil
empty-context {c} e = M.empty c (B.ContextEq.left e) , M.empty c (B.ContextEq.left e) , λ Γ ν v i → E.reflexivity

type-context : ∀ {c d a b A C} → B.ContextEq c d → M.TypeEq c a A b C → M.TypeEq d a A b C
type-context {c} {d} {a} {b} {A} {C} e p =
  M.form-context {c = c} {d = d} {r = a} {A = A} e (fst p) ,
  M.form-context {c = c} {d = d} {r = b} {A = C} e (fst (snd p)) ,
  B.equal-context {c = c} {d = d} {t = A} {u = C} e (snd (snd p))
term-context : ∀ {c d t u a b A C} → B.ContextEq c d → M.TermEq c t a A u b C → M.TermEq d t a A u b C
term-context {c} {d} {t} {u} {a} {b} {A} {C} e p =
  M.term-context {c = c} {d = d} {t = t} {r = a} {A = A} e (fst p) ,
  M.term-context {c = c} {d = d} {t = u} {r = b} {A = C} e (fst (snd p)) ,
  B.equal-context {c = c} {d = d} {t = t} {u = u} e (snd (snd p))
sub-context : ∀ {c d c′ d′ σ τ} → B.ContextEq c c′ → B.ContextEq d d′ → M.SubEq c d σ τ → M.SubEq c′ d′ σ τ
sub-context {c} {d} {c′} {d′} {σ} {τ} e f p =
  M.sub-context {c = c} {c′ = c′} {d = d} {d′ = d′} {σ = σ} e f (fst p) ,
  M.sub-context {c = c} {c′ = c′} {d = d} {d′ = d′} {σ = τ} e f (fst (snd p)) ,
  λ Γ ν v i → snd (snd p) Γ ν (B.valid-context (B.context-sym e) Γ ν v) i
