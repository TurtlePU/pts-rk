{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSClassifierFamilies where

-- Fixed classifier families needed when closing the S-domain programs.
-- Every program is ordinary literal66 code; there is no new source atom.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralPointwise as W
import NativeLiteralComposition as Comp
import NativeLiteralArrow as Arrow
import NativeLiteralCatalogue as At
import NativeTyping as N
import NativeLeibniz as L
import NativeAlgebra as A
import DependentCombinatoryReadback as Read
import BoundedReduction as R
private variable n : Nat

arrow-applied-forward : (d e : Nat) (D E : N.Term n)
  → R.Steps (R.app (R.app (P.expand (Arrow.Arrow.code d e)) D) E) (L.arrow D E)
arrow-applied-forward d e D E = R.steps-trans
  (R.steps-app (R.steps-app (Arrow.Arrow.forward d e) R.done) R.done)
  (subst (R.Steps _) (cong (λ D′ → R.pi D′ (R.shift E)) (A.substitute-shift D E))
    (R.next (R.app-left R.beta) (R.next R.beta R.done)))

sort-product-beta : (d e : Nat) (D : N.Term n)
  → R.Steps (R.app (At.subject (At.I6 d e)) D) (R.pi D (R.U e))
sort-product-beta d e D = R.next R.beta R.done

-- The two component types A→Ub and A→U(suc b) have the same rank suc a.
module MapType (a b : Nat) where
  rank = max (suc (suc a)) (suc a)
  module Build {n : Nat} = W.Binary zero zero zero zero
    (P.universe {n} a) (P.universe (suc a)) (P.universe (suc a)) (P.universe rank)
    (Arrow.Arrow.code (suc a) (suc a))
    (P.atom (At.I6 a b)) (P.atom (At.I6 a (suc b)))
  code : P.Code n
  code = Build.code
  classifier : N.Term n
  classifier = R.pi (R.U a) (R.U rank)
  typed : (Γ : N.Context n) → N.WellFormed Γ → N.Typ Γ (P.expand code) classifier
  typed Γ wf = Build.typed (N.universe a) (N.universe (suc a)) (N.universe (suc a))
    (N.universe rank) (Arrow.Arrow.typed (suc a) (suc a) Γ wf)
    (At.scheme-typed Γ (At.I6 a b)) (At.scheme-typed Γ (At.I6 a (suc b)))
  body : N.Term (suc n)
  body = L.arrow (L.arrow (R.var fzero) (R.U b)) (L.arrow (R.var fzero) (R.U (suc b)))
  normal : N.Term n
  normal = R.lam (R.U a) body
  forward : R.Steps (P.expand (code {n})) normal
  forward = R.steps-trans Build.forward (R.steps-lam R.done
    (R.steps-trans (arrow-applied-forward (suc a) (suc a)
      (R.app (R.shift (At.subject (At.I6 a b))) (R.var fzero))
      (R.app (R.shift (At.subject (At.I6 a (suc b)))) (R.var fzero)))
      (R.steps-pi (sort-product-beta a b (R.var fzero))
        (Read.rename-steps fsuc (sort-product-beta a (suc b) (R.var fzero))))))

module MapSort (a b : Nat) where
  module M = MapType a b
  module Build {n : Nat} = Comp.Instance.Applied zero zero zero
    (P.universe {n} a) (P.universe M.rank) (P.universe (suc M.rank))
    (P.atom (At.I6 M.rank zero)) M.code
  code : P.Code n
  code = Build.program
  classifier : N.Term n
  classifier = R.pi (R.U a) (R.U (suc M.rank))
  typed : (Γ : N.Context n) → N.WellFormed Γ → N.Typ Γ (P.expand code) classifier
  typed Γ wf = Build.program-typed (N.universe a) (N.universe M.rank) (N.universe (suc M.rank))
    (At.scheme-typed Γ (At.I6 M.rank zero)) (M.typed Γ wf)
  normal : N.Term n
  normal = R.lam (R.U a) (R.pi M.body (R.U zero))
  forward : R.Steps (P.expand (code {n})) normal
  forward = R.steps-trans Build.program-forward (R.steps-lam R.done
    (R.steps-trans (R.steps-app R.done (P.opened-forward M.forward))
      (R.next R.beta R.done)))
