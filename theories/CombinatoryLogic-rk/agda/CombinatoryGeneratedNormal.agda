{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryGeneratedNormal where

-- Independent intrinsic normal carriers. Relevant data is binder-free;
-- only generated SOURCE deductions certify membership. No native checker,
-- normal-term, typing derivation or conversion occurs in this module.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryNormalContextData as Data
import CombinatoryNormalDeduction as G
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalOperations as Pure
private module T = A.Syntax A.CatalogueAtom
private variable n a b r s : Nat

record Con (n : Nat) : Set where
  constructor context
  field
    telescope : Data.Telescope n
    .valid : G.Good telescope

record Ty (Γ : Con n) (r : Nat) : Set where
  constructor normal-type
  field
    code : T.Code n
    .valid : G.Form (Con.telescope Γ) r code

record Tm {Γ : Con n} (A : Ty Γ r) : Set where
  constructor normal-term
  field
    code : T.Code n
    .valid : G.Has (Con.telescope Γ) r (Ty.code A) code

record Value (Γ : Con n) : Set where
  constructor value
  field
    rank : Nat
    type : Ty Γ rank
    term : Tm type

tyOf : {Γ : Con n} → Value Γ → Σ Nat (Ty Γ)
tyOf v = Value.rank v , Value.type v

empty : Con zero
empty = context Data.empty G.empty
extension : (Γ : Con n) → Ty Γ r → Con (suc n)
extension {r = r} (context Γ wf) (normal-type D p) = context (Data.extend Γ r D) (G.extend wf p)

universe : (Γ : Con n) → Nat → Ty Γ zero
universe Γ i = normal-type (T.universe i) (G.universe i)
as-term : {Γ : Con n} (A : Ty Γ r) → Tm (universe Γ r)
as-term (normal-type A p) = normal-term A (G.code p)
as-type : {Γ : Con n} (r : Nat) → Tm (universe Γ r) → Ty Γ r
as-type r (normal-term t p) = normal-type t (G.decode p)

product : (Γ : Con n) (A : Ty Γ a) → Ty (extension Γ A) b → Ty Γ (max (suc a) b)
product {a = a} {b = b} Γ (normal-type D pD) (normal-type B pB) =
  normal-type (Atom.product (Data.declarations (Con.telescope Γ)) a b D B) (G.product pD pB)
function : (Γ : Con n) (A : Ty Γ a) {B : Ty (extension Γ A) b} → Tm B → Tm (product Γ A B)
function {a = a} Γ (normal-type D pD) {B = normal-type B pB} (normal-term t pt) =
  normal-term (C.compile-fixed (Data.declarations (Con.telescope Γ)) a D t) (G.function pD pB pt)
instantiate : (Γ : Con n) (A : Ty Γ a) (B : Ty (extension Γ A) b) → Tm A → Ty Γ b
instantiate {a = a} Γ (normal-type D pD) (normal-type B pB) (normal-term x px) =
  normal-type (Pure.instantiate (Data.declarations (Con.telescope Γ)) a B x) (G.instantiate pD pB px)
application : (Γ : Con n) (A : Ty Γ a) (B : Ty (extension Γ A) b)
  → Tm (product Γ A B) → (x : Tm A) → Tm (instantiate Γ A B x)
application {a = a} {b = b} Γ (normal-type D pD) (normal-type B pB) (normal-term f pf) (normal-term x px) =
  normal-term (Pure.apply (Data.declarations (Con.telescope Γ)) a b D B f x) (G.application pD pB pf px)

weaken-type : (Γ : Con n) (D : Ty Γ a) → Ty Γ r → Ty (extension Γ D) r
weaken-type Γ (normal-type D pD) (normal-type A pA) = normal-type (T.rename fsuc A) (G.weaken pD pA)
weaken-term : (Γ : Con n) (D : Ty Γ a) {A : Ty Γ r} → Tm A → Tm (weaken-type Γ D A)
weaken-term Γ (normal-type D pD) (normal-term t pt) = normal-term (T.rename fsuc t) (G.weaken pD pt)
newest : (Γ : Con n) (A : Ty Γ a) → Tm (weaken-type Γ A A)
newest Γ A = normal-term (T.var fzero) (G.lookup fzero)

lookup : (Γ : Con n) (i : Fin n) → Value Γ
lookup Γ i = value (fst declaration) (normal-type (snd declaration) (G.classifier (G.lookup i))) (normal-term (T.var i) (G.lookup i))
  where declaration = Data.declarations (Con.telescope Γ) i

convert : {Γ : Con n} {A : Ty Γ r} (B : Ty Γ s) → Ty.code A ≡ Ty.code B → Tm A → Tm B
convert (normal-type B pB) eq (normal-term t pt) = normal-term t (G.conversion pt pB eq)

code-type : {Γ : Con n} (A : Ty Γ r) → as-type r (as-term A) ≡ A
code-type A = refl
type-code : {Γ : Con n} (t : Tm (universe Γ r)) → as-term (as-type r t) ≡ t
type-code t = refl
