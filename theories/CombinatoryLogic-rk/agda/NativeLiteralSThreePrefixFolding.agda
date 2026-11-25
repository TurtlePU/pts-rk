{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSThreePrefixFolding where

-- Fold any typed family over the common A/B/C prefix, preserving its body.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralSCompositionStart as Start
import NativeLiteralSProductFirstTable as First
import NativeLiteralSProductMetadata as Meta
import NativeLiteralDoubleProduct as Product
import NativeLiteralDoubleProductInput as Input
import NativeLiteralDoubleVaryingAlgebra as Algebra
import NativeLiteralDoubleVaryingValue as Value
import NativeLiteralProductFolding as Fold
import NativeTyping as N
import BoundedReduction as R

module Shapes (a b c : Nat) where
  B : N.Term 1
  B = R.pi (R.var fzero) (R.U b)
  C : N.Term 2
  C = R.pi (R.var (fsuc fzero))
    (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c))
  three two one zero-prefix : N.Term 3 → N.Term zero
  three body = R.lam (R.U a) (R.lam B (R.lam C body))
  two body = R.lam (R.U a) (R.lam B (R.pi C body))
  one body = R.lam (R.U a) (R.pi B (R.pi C body))
  zero-prefix body = R.pi (R.U a) (R.pi B (R.pi C body))
  open-three : {f : N.Term zero} {body : N.Term 3}
    → R.Steps f (three body)
    → R.Steps (R.app (R.shift (Algebra.at₂ f)) (R.var fzero)) body
  open-three {f} {body} p = P.opened-forward {f = Algebra.at₂ f} {D = C} {body = body}
    (P.opened-forward {f = R.app (R.shift f) (R.var fzero)} {D = B} {body = R.lam C body}
      (P.opened-forward {f = f} {D = R.U a} {body = R.lam B (R.lam C body)} p))
  open-two : {f : N.Term zero} {body : N.Term 3}
    → R.Steps f (two body) → R.Steps (Algebra.at₂ f) (R.pi C body)
  open-two {f} {body} p = P.opened-forward
    {f = R.app (R.shift f) (R.var fzero)} {D = B} {body = R.pi C body}
    (P.opened-forward {f = f} {D = R.U a} {body = R.lam B (R.pi C body)} p)
  fold-two-forward : {f : N.Term zero} {body : N.Term 3}
    → R.Steps f (two body) → R.Steps (Meta.folded a b f) (one body)
  fold-two-forward {f} {body} p = R.steps-lam R.done
    (R.steps-pi R.done (open-two {f = f} {body = body} p))

module Build (a b c q : Nat) (F : P.Code zero)
  (hF : N.Typ N.empty (P.expand F)
    (Input.input a b (max (suc a) (suc b)) q (Start.Build.source a b c First.s1))) where
  k = max (suc a) (suc b)
  r2 = max (suc k) q
  r1 = max (suc (suc a)) r2
  D : P.Code zero
  D = Start.Build.G a b c First.s1
  hD : N.Typ N.empty (P.expand D) (Meta.sort₂ a b k)
  hD = Start.Build.hG a b c First.s1
  source = Start.Build.source a b c First.s1
  path : R.Steps (P.expand D) source
  path = Start.Build.source-forward a b c First.s1
  hF′ : N.Typ N.empty (P.expand F) (Input.input a b k q (P.expand D))
  hF′ = Input.retarget {a = a} {b = b} {d = k} {e = q}
    {D = P.expand D} {D′ = source} {F = P.expand F} hD path hF
  code2 : P.Code zero
  code2 = Product.Build.code a b k q D F hD hF′
  typed2 : N.Typ N.empty (P.expand code2) (Meta.sort₂ a b r2)
  typed2 = Product.Build.typed a b k q D F hD hF′
  domain-forward : R.Steps (Algebra.at₂ (P.expand D)) (Shapes.C a b c)
  domain-forward = R.steps-trans (Value.at₂-steps {f = P.expand D} {g = source} path)
    (R.rounds-sound 4 (Algebra.at₂ source))
  forward2 : {body : N.Term 3} → R.Steps (P.expand F) (Shapes.three a b c body)
    → R.Steps (P.expand code2) (Shapes.two a b c body)
  forward2 {body} p = R.steps-trans (Product.Build.forward a b k q D F hD hF′)
    (R.steps-lam R.done (R.steps-lam R.done
      (R.steps-pi domain-forward (Shapes.open-three a b c {f = P.expand F} {body = body} p))))
  code1 : P.Code zero
  code1 = Meta.Fold.code a b r2 code2
  typed1 = Meta.Fold.typed a b r2 code2 typed2
  forward1 : {body : N.Term 3} → R.Steps (P.expand F) (Shapes.three a b c body)
    → R.Steps (P.expand code1) (Shapes.one a b c body)
  forward1 {body} p = R.steps-trans
    {t = P.expand code1} {u = Meta.folded a b (P.expand code2)} {v = Shapes.one a b c body}
    (Meta.Fold.forward a b r2 code2 {u = P.expand code2} R.done)
    (Shapes.fold-two-forward a b c {f = P.expand code2} {body = body} (forward2 {body = body} p))

  code0 : P.Code zero
  code0 = Fold.Outer.code a r1 code1
  typed0 = Fold.Outer.typed a r1 code1 typed1
  forward0 : {body : N.Term 3} → R.Steps (P.expand F) (Shapes.three a b c body)
    → R.Steps (P.expand code0) (Shapes.zero-prefix a b c body)
  forward0 {body} p = Fold.Outer.forward a r1 code1 {body = R.pi (Shapes.B a b c) (R.pi (Shapes.C a b c) body)} (forward1 {body = body} p)
