{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalConstructors where

-- Original constructor clauses on the actual source graph. These prepare a
-- structural typing fold; native conversion/classifier alignment is separate.
open import PTSPrelude
import NativeTyping as N
import BoundedReduction as Raw
import StrongCombinatory as C
import CombinatoryOriginalGraph as G
import CombinatoryOriginalContexts as Context
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryQuotientAbstraction as Lambda
import CombinatoryLogical as Logical
private variable n : Nat
private variable Γ : C.Con

record Form (ν : G.Environment n Γ) (A : N.Term n) (a : Nat) : Set where
  constructor form
  field
    type : C.Ty Γ a
    graph : G.Graph ν A (Codes.code type)

code : {ν : G.Environment n Γ} {A : N.Term n} {a : Nat}
  → Form ν A a → Context.Typed ν A (Raw.U a)
code {a = a} D = Context.typed zero (C.U a) (Codes.code (Form.type D))
  (Codes.sorted (Form.type D)) (Form.graph D)
  (G.at-value (sym (Codes.code-universe a)) (G.universe a))

from-code : {ν : G.Environment n Γ} {A : N.Term n} (a : Nat)
  (v : C.Tm Γ) (p : C.tyOf v ≡ (zero , C.U a)) → G.Graph ν A v → Form ν A a
from-code a v p g = form (C.El a v p) (G.at-value (sym (Codes.code-decoded v p)) g)

universe : {ν : G.Environment n Γ} (i : Nat) → Context.Typed ν (Raw.U i) (Raw.U zero)
universe i = code (form (C.U i) (G.at-value (sym (Codes.code-universe i)) (G.universe i)))

product : {ν : G.Environment n Γ} {A : N.Term n} {B : N.Term (suc n)} {a b : Nat}
  (D : Form ν A a) → Form (C.extendEnv ν (Form.type D)) B b
  → Context.Typed ν (Raw.pi A B) (Raw.U (max (suc a) b))
product D E = code (form (C.Pi (Form.type D) (Form.type E))
  (G.product (Form.type D) (Form.type E) (Form.graph D) (Form.graph E)))

abstraction : {ν : G.Environment n Γ} {A : N.Term n} {body B : N.Term (suc n)} {a : Nat}
  (D : Form ν A a) → Context.Typed (C.extendEnv ν (Form.type D)) body B
  → Context.Typed ν (Raw.lam A body) (Raw.pi A B)
abstraction {a = a} D b = Context.typed (max (suc a) (Context.Typed.rank b))
  (C.Pi (Form.type D) (Context.Typed.type b)) (Lambda.abstraction (Form.type D) (Context.Typed.value b))
  (Lambda.classifier (Form.type D) (Context.Typed.type b) (Context.Typed.value b) (Context.Typed.classifier b))
  (G.abstraction (Form.type D) (Context.Typed.value b) (Form.graph D) (Context.Typed.subject b))
  (G.product (Form.type D) (Context.Typed.type b) (Form.graph D) (Context.Typed.annotation b))

application : {ν : G.Environment n Γ} {A f x : N.Term n} {B : N.Term (suc n)} {a b : Nat}
  (D : Form ν A a) (E : Form (C.extendEnv ν (Form.type D)) B b)
  (u v : C.Tm Γ)
  → C.tyOf u ≡ (max (suc a) b , C.Pi (Form.type D) (Form.type E))
  → (px : C.tyOf v ≡ (a , Form.type D))
  → G.Graph ν f u → G.Graph ν x v
  → Context.Typed ν (Raw.app f x) (Raw.substitute B x)
application {ν = ν} {a = a} {b} D E u v pu px gf gx = Context.typed b
  (C.subTy (Form.type E) substitution) (C.app-guarded (Form.type D) (Form.type E) u v pu guard)
  refl (G.application (C.makeAp (Form.type D) (Form.type E) pu px) gf gx)
  (G.at-value (sym (Codes.code-substitution (Form.type E) substitution))
    (G.substitute ν (Form.type D) (Form.graph E) gx guard))
  where
  guard = Logical.argument-guard (Form.type D) v px
  substitution = C.single (Form.type D) v guard
