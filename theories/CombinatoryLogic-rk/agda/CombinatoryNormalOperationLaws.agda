{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalOperationLaws where

-- Explicit code equations and independence from input certificate histories.
-- The whole-record guarantee is supplied separately by deterministic repacking.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryCanonicalOperations as Pure
import CombinatoryNormalAlgebra as N
import NativeTyping as Native
private module T = A.Syntax A.CatalogueAtom
private variable n a b : Nat

function-code : {Γ : Native.Context n} {Δ : C.Context n}
  (A : N.Type Γ Δ a) {B : N.Type (N.native-extension A) (N.code-extension A) b} (t : N.Term B)
  → N.Term.code (N.function A t) ≡ C.compile-fixed Δ a (N.Type.code A) (N.Term.code t)
function-code A t = refl

product-code : {Γ : Native.Context n} {Δ : C.Context n}
  (A : N.Type Γ Δ a) (B : N.Type (N.native-extension A) (N.code-extension A) b)
  → N.Type.code (N.product A B) ≡ Atom.product Δ a b (N.Type.code A) (N.Type.code B)
product-code A B = refl

application-code : {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b)
  (f : N.Term (N.product A B)) (x : N.Term A)
  → N.Term.code (N.application wf A B f x)
    ≡ Pure.apply Δ a b (N.Type.code A) (N.Type.code B) (N.Term.code f) (N.Term.code x)
application-code wf A B f x = refl

instantiate-code : {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (A : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b) (x : N.Term A)
  → N.Type.code (N.instantiate wf A B x) ≡ Pure.instantiate Δ a (N.Type.code B) (N.Term.code x)
instantiate-code wf A B x = refl

application-independent : {Γ : Native.Context n} {Δ : C.Context n}
  (wf wf′ : Native.WellFormed Γ) (A A′ : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b)
  (B′ : N.Type (N.native-extension A′) (N.code-extension A′) b)
  (f : N.Term (N.product A B)) (f′ : N.Term (N.product A′ B′)) (x : N.Term A) (x′ : N.Term A′)
  → N.Type.code A ≡ N.Type.code A′ → N.Type.code B ≡ N.Type.code B′
  → N.Term.code f ≡ N.Term.code f′ → N.Term.code x ≡ N.Term.code x′
  → N.Term.code (N.application wf A B f x) ≡ N.Term.code (N.application wf′ A′ B′ f′ x′)
application-independent {a = a} {b = b} {Δ = Δ} wf wf′ A A′ B B′ f f′ x x′ eA eB ef ex i =
  Pure.apply Δ a b (eA i) (eB i) (ef i) (ex i)

instantiate-independent : {Γ : Native.Context n} {Δ : C.Context n}
  (wf wf′ : Native.WellFormed Γ) (A A′ : N.Type Γ Δ a)
  (B : N.Type (N.native-extension A) (N.code-extension A) b)
  (B′ : N.Type (N.native-extension A′) (N.code-extension A′) b)
  (x : N.Term A) (x′ : N.Term A′)
  → N.Type.code B ≡ N.Type.code B′ → N.Term.code x ≡ N.Term.code x′
  → N.Type.code (N.instantiate wf A B x) ≡ N.Type.code (N.instantiate wf′ A′ B′ x′)
instantiate-independent {a = a} {Δ = Δ} wf wf′ A A′ B B′ x x′ eB ex i = Pure.instantiate Δ a (eB i) (ex i)
