{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalValues where

-- A normal value carries its COMPUTED canonical classifier. Keeping that
-- classifier inside the record avoids expanding it at every module boundary.
-- Code projections are transparent and never inspect certificate fields.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import NativeTyping as Native
private module T = A.Syntax A.CatalogueAtom
private variable n a r : Nat

record Value (Γ : Native.Context n) (Δ : C.Context n) : Set where
  constructor value
  field
    rank : Nat
    type : N.Type Γ Δ rank
    term : N.Term type

pack : {Γ : Native.Context n} {Δ : C.Context n} {D : N.Type Γ Δ r} → N.Term D → Value Γ Δ
pack {r = r} {D = D} t = value r D t

code : {Γ : Native.Context n} {Δ : C.Context n} → Value Γ Δ → T.Code n
code v = N.Term.code (Value.term v)

classifier : {Γ : Native.Context n} {Δ : C.Context n} → Value Γ Δ → T.Code n
classifier v = N.Type.code (Value.type v)

function : {Γ : Native.Context n} {Δ : C.Context n} (D : N.Type Γ Δ a)
  → Value (N.native-extension D) (N.code-extension D) → Value Γ Δ
function D v = pack (N.function D (Value.term v))

function-code : {Γ : Native.Context n} {Δ : C.Context n} (D : N.Type Γ Δ a)
  (v : Value (N.native-extension D) (N.code-extension D))
  → code (function D v) ≡ C.compile-fixed Δ a (N.Type.code D) (code v)
function-code D v = refl
