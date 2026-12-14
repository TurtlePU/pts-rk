{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicCertificates where

-- Four intrinsic certificate sorts over the EXISTING binder-free data.
-- Expanded lambda/Pi shapes occur only in finite proof certificates; no
-- native judgment, checker, normalization or semantic oracle is imported.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero)
import BoundedReduction as Raw
import CombinatoryAnnotatedCode as A
import CombinatoryLiteralReadback as L
import CombinatoryLiteralHeads as Heads
import CombinatoryExpansionTyping as E
module Code = A.Syntax A.CatalogueAtom
private variable n m : Nat

shape : L.Shape n → E.Shape n
shape (L.universe r) = Raw.U r
shape (L.variable-term i) = Raw.var i
shape (L.application f x) = Raw.app (shape f) (shape x)
shape (L.function A t) = Raw.lam (shape A) (shape t)
shape (L.product A B) = Raw.pi (shape A) (shape B)

expand : Code.Code n → E.Shape n
expand (Code.universe r) = Raw.U r
expand (Code.atom h) = shape (Heads.head h)
expand (Code.var i) = Raw.var i
expand (Code.application a b D F f x) = Raw.app (expand f) (expand x)

opened : Code.Code n → E.Shape (suc n)
opened F = Raw.app (Raw.shift (expand F)) (Raw.var fzero)

-- Context and substitution carriers contain only ranks and source codes.
data Context : Nat → Set where
  empty : Context zero
  extend : Context n → Nat → Code.Code n → Context (suc n)

context : Context n → E.Context n
context empty = E.empty
context (extend Γ r D) = E.extend (context Γ) (expand D)

data Images (n : Nat) : Nat → Set where
  nil : Images n zero
  cons : Code.Code n → Images n m → Images n (suc m)

images : Images n m → E.Images n m
images nil = E.nil
images (cons t σ) = E.cons (expand t) (images σ)

at : Images n m → Fin m → Code.Code n
at nil ()
at (cons t σ) i = Raw.caseFin i t (at σ)

-- Every discarded application annotation has its own finite certificate.
data Coherent (Γ : Context n) : Code.Code n → Set where
  universe : (r : Nat) → Coherent Γ (Code.universe r)
  atom : (h : A.CatalogueAtom) → Coherent Γ (Code.atom h)
  free : (i : Fin n) → Coherent Γ (Code.var i)
  application : {a b : Nat} {D F f x : Code.Code n}
    → Coherent Γ D → Coherent Γ F → Coherent Γ f → Coherent Γ x
    → E.Typing (context Γ) (expand D) (Raw.U a)
    → E.Typing (context Γ) (expand F) (Raw.pi (expand D) (Raw.U b))
    → E.Typing (context Γ) (expand f) (Raw.pi (expand D) (opened F))
    → E.Typing (context Γ) (expand x) (expand D)
    → Coherent Γ (Code.application a b D F f x)

data Good : Context n → Set where
  empty : Good empty
  extend : {Γ : Context n} {r : Nat} {D : Code.Code n}
    → Good Γ → Coherent Γ D → E.Typing (context Γ) (expand D) (Raw.U r)
    → Good (extend Γ r D)

record Form (Γ : Context n) (r : Nat) (D : Code.Code n) : Set where
  constructor form
  field
    good : Good Γ
    coherent : Coherent Γ D
    sorted : E.Typing (context Γ) (expand D) (Raw.U r)

record Has (Γ : Context n) (t : Code.Code n) (r : Nat) (D : Code.Code n) : Set where
  constructor has
  field
    classifier : Form Γ r D
    coherent : Coherent Γ t
    typed : E.Typing (context Γ) (expand t) (expand D)

data CoherentImages (Γ : Context n) : Images n m → Set where
  nil : CoherentImages Γ nil
  cons : {t : Code.Code n} {σ : Images n m}
    → Coherent Γ t → CoherentImages Γ σ → CoherentImages Γ (cons t σ)

record Sub (Γ : Context n) (Δ : Context m) (σ : Images n m) : Set where
  constructor sub
  field
    domain : Good Γ
    codomain : Good Δ
    coherent : CoherentImages Γ σ
    typed : E.Substitution (context Γ) (context Δ) (images σ)

-- The data projections do not inspect any derivation or execute normalization.
record Con : Set where
  constructor con
  field
    length : Nat
    code : Context length
    certificate : Good code

record Ty (Γ : Con) (r : Nat) : Set where
  constructor ty
  field
    code : Code.Code (Con.length Γ)
    certificate : Form (Con.code Γ) r code

record Tm (Γ : Con) : Set where
  constructor tm
  field
    code : Code.Code (Con.length Γ)
    rank : Nat
    classifier : Code.Code (Con.length Γ)
    certificate : Has (Con.code Γ) code rank classifier

record Arrow (Γ Δ : Con) : Set where
  constructor arrow
  field
    code : Images (Con.length Γ) (Con.length Δ)
    certificate : Sub (Con.code Γ) (Con.code Δ) code
