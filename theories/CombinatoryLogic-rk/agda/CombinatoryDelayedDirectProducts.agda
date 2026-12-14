{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedDirectProducts where

-- Pi/application laws for the literal proof-side expansion of delayed data.
-- Both endpoint certificates are constructed; equality never supplies typing.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (~_)
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as Raw
import CatalogueStages as St
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedExpansion as X
open import CombinatoryDelayedDirectCertificates
import CombinatoryDelayedDirectPoints as P
import CombinatoryExpansionTyping as E
import CombinatoryExpansionEquality as Eq
import CombinatoryExpansionSubstitutions as S
import CombinatoryExpansionActions as Action
import CombinatoryRankedExpansionContexts as Context
private variable n m : Nat

product-congruence : {Γ : D.Context n} {a b : Nat} {A F : D.Type n}
  {B G : D.Type (suc n)}
  → TypeEq Γ a A a F → TypeEq (D.Context.extend Γ a A) b B b G
  → Form (D.Context.extend Γ a F) b G
  → TypeEq Γ (max (suc a) b) (D.Type.product a b A B)
      (max (suc a) b) (D.Type.product a b F G)
product-congruence e d p = type-equal
  (P.type-product (TypeEq.left e) (TypeEq.left d))
  (P.type-product (TypeEq.right e) p)
  (Eq.product (TypeEq.equal e) (TypeEq.equal d))

application-congruence : {Γ : D.Context n} {a b : Nat} {A F : D.Type n}
  {B G : D.Type (suc n)} {f h x y : D.Term n}
  → TypeEq Γ a A a F → TypeEq (D.Context.extend Γ a A) b B b G
  → Form (D.Context.extend Γ a F) b G
  → TermEq Γ f (max (suc a) b) (D.Type.product a b A B)
      h (max (suc a) b) (D.Type.product a b F G)
  → TermEq Γ x a A y a F
  → TermEq Γ (D.Term.application a b A B f x) b
      (D.Type.action (D.Context.extend Γ a A) B (D.singleton Γ a A x))
      (D.Term.application a b F G h y) b
      (D.Type.action (D.Context.extend Γ a F) G (D.singleton Γ a F y))
application-congruence e d p f x = term-equal
  (P.term-application (TypeEq.left e) (TypeEq.left d) (TermEq.left f) (TermEq.left x))
  (P.term-application (TypeEq.right e) p (TermEq.right f) (TermEq.right x))
  (Eq.application (TermEq.equal f) (TermEq.equal x))

lift : (Γ : D.Context n) (Δ : D.Context m) (a : Nat) (A : D.Type m)
  → D.Substitution n m → D.Substitution (suc n) (suc m)
lift Γ Δ a A σ = D.Substitution.pair a A
  (D.Substitution.compose Γ (D.Substitution.weakening Γ a (D.Type.action Δ A σ)) σ)
  D.Term.newest

lift-tail : (Γ : D.Context n) (Δ : D.Context m) (a : Nat) (A : D.Type m)
  (σ : D.Substitution n m) (i : Fin m)
  → E.at (X.substitution
      (D.Substitution.compose Γ (D.Substitution.weakening Γ a (D.Type.action Δ A σ)) σ)) i
    ≡ Raw.shift (E.at (X.substitution σ) i)
lift-tail {n} Γ Δ a A σ i =
  cong (λ τ → E.at τ i) (P.map-exact (E.at (X.tabulate n (λ j → Raw.var (fsuc j)))) (X.substitution σ))
  ∙ Action.lookup-map (E.at (X.tabulate n (λ j → Raw.var (fsuc j)))) (X.substitution σ) i
  ∙ S.replace-cong _ _ (P.tabulate-at n (λ j → Raw.var (fsuc j))) (E.at (X.substitution σ) i)
  ∙ P.replace-shift (E.at (X.substitution σ) i)

lift-exact : (Γ : D.Context n) (Δ : D.Context m) (a : Nat) (A : D.Type m)
  (σ : D.Substitution n m) (i : Fin (suc m))
  → E.at (X.substitution (lift Γ Δ a A σ)) i ≡ Raw.liftSubstitution (E.at (X.substitution σ)) i
lift-exact Γ Δ a A σ i = St.fin-cases
  (λ i → E.at (X.substitution (lift Γ Δ a A σ)) i ≡ Raw.liftSubstitution (E.at (X.substitution σ)) i)
  i refl (lift-tail Γ Δ a A σ)

images-eta : (σ : E.Images n m) → S.images m (E.at σ) ≡ σ
images-eta E.nil = refl
images-eta (E.cons t σ) = cong (E.cons t) (images-eta σ)

lift-typed : {Γ : D.Context n} {Δ : D.Context m} {a : Nat} {A : D.Type m}
  {σ : D.Substitution n m} → Form Δ a A → Sub Γ Δ σ
  → Sub (D.Context.extend Γ a (D.Type.action Δ A σ)) (D.Context.extend Δ a A)
      (lift Γ Δ a A σ)
lift-typed {Γ = Γ} {Δ} {a} {A} {σ} p q = sub
  (Context.extend (Sub.domain q) (Form.sorted (P.type-action p q)))
  (Context.extend (Sub.codomain q) (Form.sorted p))
  (subst (E.Substitution (under (D.Context.extend Γ a (D.Type.action Δ A σ)))
      (under (D.Context.extend Δ a A))) (images-eta (X.substitution (lift Γ Δ a A σ)))
    (S.certify (under (D.Context.extend Δ a A)) (E.at (X.substitution (lift Γ Δ a A σ)))
      (λ i → transport (λ j → E.Typing (under (D.Context.extend Γ a (D.Type.action Δ A σ)))
        (lift-exact Γ Δ a A σ i (~ j))
        (Raw.replace (λ k → lift-exact Γ Δ a A σ k (~ j)) (E.lookup (under (D.Context.extend Δ a A)) i)))
        (Action.lift {Γ = under Δ} {Δ = under Γ} {σ = E.at (X.substitution σ)}
          (Action.pointwise {Γ = under Γ} {Δ = under Δ} {σ = X.substitution σ}
            (Sub.typed q)) (X.type A) i))))

product-action : {Γ : D.Context n} {Δ : D.Context m} {a b : Nat}
  {A : D.Type m} {B : D.Type (suc m)} {σ : D.Substitution n m}
  → Form Δ a A → Form (D.Context.extend Δ a A) b B → Sub Γ Δ σ
  → TypeEq Γ (max (suc a) b) (D.Type.action Δ (D.Type.product a b A B) σ)
      (max (suc a) b) (D.Type.product a b (D.Type.action Δ A σ)
        (D.Type.action (D.Context.extend Δ a A) B (lift Γ Δ a A σ)))
product-action {Γ = Γ} {Δ} {a} {A = A} {B} {σ} p q s = type-equal
  (P.type-action (P.type-product p q) s)
  (P.type-product (P.type-action p s) (P.type-action q (lift-typed p s)))
  (subst (E.Equal (Raw.replace (E.at (X.substitution σ)) (Raw.pi (X.type A) (X.type B))))
    (cong (Raw.pi (Raw.replace (E.at (X.substitution σ)) (X.type A)))
      (S.replace-cong _ _ (λ i → sym (lift-exact Γ Δ a A σ i)) (X.type B))) E.reflexivity)

application-action : {Γ : D.Context n} {Δ : D.Context m} {a b : Nat}
  {A : D.Type m} {B : D.Type (suc m)} {f x : D.Term m} {σ : D.Substitution n m}
  → Form Δ a A → Form (D.Context.extend Δ a A) b B
  → Has Δ f (max (suc a) b) (D.Type.product a b A B) → Has Δ x a A → Sub Γ Δ σ
  → TermEq Γ (D.Term.action Δ (D.Term.application a b A B f x) σ) b
      (D.Type.action Δ (D.Type.action (D.Context.extend Δ a A) B (D.singleton Δ a A x)) σ)
      (D.Term.application a b (D.Type.action Δ A σ)
        (D.Type.action (D.Context.extend Δ a A) B (lift Γ Δ a A σ))
        (D.Term.action Δ f σ) (D.Term.action Δ x σ)) b
      (D.Type.action (D.Context.extend Γ a (D.Type.action Δ A σ))
        (D.Type.action (D.Context.extend Δ a A) B (lift Γ Δ a A σ))
        (D.singleton Γ a (D.Type.action Δ A σ) (D.Term.action Δ x σ)))
application-action p q f x s = term-equal
  (P.term-action (P.term-application p q f x) s)
  (P.term-application (P.type-action p s) (P.type-action q (lift-typed p s))
    (P.term-convert (P.term-action f s) (product-action p q s)) (P.term-action x s))
  E.reflexivity
