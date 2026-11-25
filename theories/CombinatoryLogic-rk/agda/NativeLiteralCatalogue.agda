{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralCatalogue where

-- The literal 66 numerical schemes of the Rocq reference catalogue.
-- No raw term or typing derivation is an atom parameter. Every declaration
-- below is justified by the ORIGINAL six typing rules in any context.
-- Arithmetic in the S classifier table retains its original product ranks.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import BoundedReduction as R
import NativeTyping as N
import NativeApplicativeHilbert as H
import NativeCombinators as Base
import NativeCatalogueTelescope as Telescope
import CatalogueBasis as Basis
import CatalogueStages as Stages

private
  variable n : Nat
  max-suc : (a : Nat) → max (suc a) a ≡ suc a
  max-suc zero = refl
  max-suc (suc a) = cong suc (max-suc a)

  max-absorb : (a b : Nat) → max (suc a) (max (suc b) a) ≡ max (suc a) (suc b)
  max-absorb zero b = refl
  max-absorb (suc a) zero = cong suc (max-suc a)
  max-absorb (suc a) (suc b) = cong suc (max-absorb a b)

data Label : Set where
  P1 : Nat → Nat → Label
  P2 : Nat → Nat → Nat → Label
  P3 : Nat → Nat → Nat → Label
  P4 : Nat → Nat → Label
  P5 : Nat → Nat → Label
  P6 : Nat → Nat → Label
  P7 : Nat → Nat → Nat → Label
  P8 : Nat → Nat → Nat → Label
  P9 : Nat → Nat → Nat → Label
  P10 : Nat → Nat → Nat → Label
  P11 : Nat → Nat → Nat → Label
  I1 : Nat → Label
  I2 : Nat → Label
  I3 : Nat → Label
  I4 : Nat → Label
  I5 : Nat → Nat → Label
  I6 : Nat → Nat → Label
  I7 : Nat → Nat → Label
  K1 : Nat → Nat → Label
  K2 : Nat → Nat → Label
  K3 : Nat → Nat → Label
  K4 : Nat → Nat → Label
  K5 : Nat → Nat → Label
  K6 : Nat → Nat → Label
  K7 : Nat → Nat → Nat → Label
  K8 : Nat → Nat → Nat → Label
  K9 : Nat → Nat → Nat → Label
  K10 : Nat → Nat → Nat → Label
  K11 : Nat → Nat → Nat → Label
  K12 : Nat → Nat → Nat → Label
  K13 : Nat → Nat → Nat → Label
  K14 : Nat → Nat → Nat → Label
  K15 : Nat → Nat → Nat → Label
  K16 : Nat → Nat → Nat → Label
  K17 : Nat → Nat → Nat → Label
  K18 : Nat → Nat → Nat → Label
  S1 : Nat → Nat → Nat → Nat → Label
  S2 : Nat → Nat → Nat → Nat → Label
  S3 : Nat → Nat → Nat → Nat → Label
  S4 : Nat → Nat → Nat → Nat → Label
  S5 : Nat → Nat → Nat → Nat → Label
  S6 : Nat → Nat → Nat → Nat → Label
  S7 : Nat → Nat → Nat → Nat → Label
  S8 : Nat → Nat → Nat → Nat → Label
  S9 : Nat → Nat → Nat → Nat → Label
  S10 : Nat → Nat → Nat → Nat → Label
  S11 : Nat → Nat → Nat → Nat → Label
  S12 : Nat → Nat → Nat → Nat → Label
  S13 : Nat → Nat → Nat → Nat → Label
  S14 : Nat → Nat → Nat → Nat → Label
  S15 : Nat → Nat → Nat → Nat → Label
  S16 : Nat → Nat → Nat → Nat → Label
  S17 : Nat → Nat → Nat → Nat → Label
  S18 : Nat → Nat → Nat → Nat → Label
  S19 : Nat → Nat → Nat → Nat → Label
  S20 : Nat → Nat → Nat → Nat → Label
  S21 : Nat → Nat → Nat → Nat → Label
  S22 : Nat → Nat → Nat → Nat → Label
  S23 : Nat → Nat → Nat → Nat → Label
  S24 : Nat → Nat → Nat → Nat → Label
  S25 : Nat → Nat → Nat → Nat → Label
  S26 : Nat → Nat → Nat → Nat → Label
  S27 : Nat → Nat → Nat → Nat → Label
  S28 : Nat → Nat → Nat → Nat → Label
  S29 : Nat → Nat → Nat → Nat → Label
  S30 : Nat → Nat → Nat → Nat → Label

subject : Label → N.Term n
subject (P1 a b) = (R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (R.pi (R.var (fsuc fzero)) (R.app (R.var (fsuc fzero)) (R.var fzero)))))
subject (P2 a b c) = (R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.U c)))
subject (P3 a b c) = (R.lam (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.U c)))
subject (P4 a c) = (R.lam (R.U a) (R.U c))
subject (P5 a c) = (R.pi (R.U a) (R.U c))
subject (P6 a b) = (R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (R.lam (R.var (fsuc fzero)) (R.app (R.var (fsuc fzero)) (R.var fzero)))))
subject (P7 a b c) = (R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.pi (R.var (fsuc fzero)) (R.U c))))
subject (P8 a b c) = (R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (R.U c)))
subject (P9 a b c) = (R.lam (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.pi (R.var (fsuc fzero)) (R.U c))))
subject (P10 a b c) = (R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (R.pi (R.var (fsuc fzero)) (R.U c))))
subject (P11 a b c) = (R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (R.lam (R.var (fsuc fzero)) (R.U c))))
subject (I1 a) = (R.lam (R.U a) (R.lam (R.var fzero) (R.var fzero)))
subject (I2 a) = (R.pi (R.U a) (R.pi (R.var fzero) (R.var (fsuc fzero))))
subject (I3 a) = (R.lam (R.U a) (R.pi (R.var fzero) (R.var (fsuc fzero))))
subject (I4 a) = (R.lam (R.U a) (R.lam (R.var fzero) (R.var (fsuc fzero))))
subject (I5 a b) = (R.pi (R.U a) (R.pi (R.var fzero) (R.U b)))
subject (I6 a b) = (R.lam (R.U a) (R.pi (R.var fzero) (R.U b)))
subject (I7 a b) = (R.lam (R.U a) (R.lam (R.var fzero) (R.U b)))
subject (K1 a b) = (R.lam (R.U a) (R.lam (R.U b) (R.lam (R.var (fsuc fzero)) (R.lam (R.var (fsuc fzero)) (R.var (fsuc fzero))))))
subject (K2 a b) = (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.var (fsuc (fsuc (fsuc fzero))))))))
subject (K3 a b) = (R.lam (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.var (fsuc (fsuc (fsuc fzero))))))))
subject (K4 a b) = (R.lam (R.U a) (R.lam (R.U b) (R.pi (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.var (fsuc (fsuc (fsuc fzero))))))))
subject (K5 a b) = (R.lam (R.U a) (R.lam (R.U b) (R.lam (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.var (fsuc (fsuc (fsuc fzero))))))))
subject (K6 a b) = (R.lam (R.U a) (R.lam (R.U b) (R.lam (R.var (fsuc fzero)) (R.lam (R.var (fsuc fzero)) (R.var (fsuc (fsuc (fsuc fzero))))))))
subject (K7 a b c) = (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.U c)))))
subject (K8 a b c) = (R.lam (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.U c)))))
subject (K9 a b c) = (R.lam (R.U a) (R.lam (R.U b) (R.pi (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.U c)))))
subject (K10 a b c) = (R.lam (R.U a) (R.lam (R.U b) (R.lam (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.U c)))))
subject (K11 a b c) = (R.lam (R.U a) (R.lam (R.U b) (R.lam (R.var (fsuc fzero)) (R.lam (R.var (fsuc fzero)) (R.U c)))))
subject (K12 a b c) = (R.pi (R.U a) (R.pi (R.U b) (R.U c)))
subject (K13 a b c) = (R.lam (R.U a) (R.pi (R.U b) (R.U c)))
subject (K14 a b c) = (R.lam (R.U a) (R.lam (R.U b) (R.U c)))
subject (K15 a b c) = (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.U c))))
subject (K16 a b c) = (R.lam (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.U c))))
subject (K17 a b c) = (R.lam (R.U a) (R.lam (R.U b) (R.pi (R.var (fsuc fzero)) (R.U c))))
subject (K18 a b c) = (R.lam (R.U a) (R.lam (R.U b) (R.lam (R.var (fsuc fzero)) (R.U c))))
subject (S1 a b c d) = Base.S a b c
subject (S2 a b c d) = Telescope.subject (Stages.full (Basis.S a b c) fzero)
subject (S3 a b c d) = Telescope.subject (Stages.full (Basis.S a b c) (fsuc fzero))
subject (S4 a b c d) = Telescope.subject (Stages.full (Basis.S a b c) (fsuc (fsuc fzero)))
subject (S5 a b c d) = Telescope.subject (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc fzero))))
subject (S6 a b c d) = Telescope.subject (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))))
subject (S7 a b c d) = Telescope.subject (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
subject (S8 a b c d) = Telescope.subject (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
subject (S9 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) fzero d)
subject (S10 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc fzero) d)
subject (S11 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) d)
subject (S12 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) d)
subject (S13 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero d)
subject (S14 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) d)
subject (S15 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) d)
subject (S16 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) d)
subject (S17 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) d)
subject (S18 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero d)
subject (S19 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) d)
subject (S20 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) d)
subject (S21 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) d)
subject (S22 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) d)
subject (S23 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) d)
subject (S24 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero d)
subject (S25 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) d)
subject (S26 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) d)
subject (S27 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) d)
subject (S28 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) d)
subject (S29 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) d)
subject (S30 a b c d) = Telescope.subject (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) d)

classifier : Label → N.Term n
classifier (P1 a b) = (R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.U (max (suc a) b))))
classifier (P2 a b c) = (R.U (suc (suc a)))
classifier (P3 a b c) = (R.pi (R.U a) (R.U (suc (suc a))))
classifier (P4 a c) = (R.pi (R.U a) (R.U 0))
classifier (P5 a c) = (R.U 1)
classifier (P6 a b) = (R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.pi (R.var (fsuc fzero)) (R.U b))))
classifier (P7 a b c) = (R.U (suc (suc a)))
classifier (P8 a b c) = (R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.U 0)))
classifier (P9 a b c) = (R.pi (R.U a) (R.U (suc (suc a))))
classifier (P10 a b c) = (R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.U (suc a))))
classifier (P11 a b c) = (R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.pi (R.var (fsuc fzero)) (R.U 0))))
classifier (I1 a) = (R.pi (R.U a) (R.pi (R.var fzero) (R.var (fsuc fzero))))
classifier (I2 a) = (R.U (suc a))
classifier (I3 a) = (R.pi (R.U a) (R.U (suc a)))
classifier (I4 a) = (R.pi (R.U a) (R.pi (R.var fzero) (R.U a)))
classifier (I5 a b) = (R.U (suc a))
classifier (I6 a b) = (R.pi (R.U a) (R.U (suc a)))
classifier (I7 a b) = (R.pi (R.U a) (R.pi (R.var fzero) (R.U 0)))
classifier (K1 a b) = (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.var (fsuc (fsuc (fsuc fzero))))))))
classifier (K2 a b) = (R.U (suc (max a b)))
classifier (K3 a b) = (R.pi (R.U a) (R.U (suc (max a b))))
classifier (K4 a b) = (R.pi (R.U a) (R.pi (R.U b) (R.U (suc (max a b)))))
classifier (K5 a b) = (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.U (max (suc b) a)))))
classifier (K6 a b) = (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.U a)))))
classifier (K7 a b c) = (R.U (suc (max a b)))
classifier (K8 a b c) = (R.pi (R.U a) (R.U (suc (max a b))))
classifier (K9 a b c) = (R.pi (R.U a) (R.pi (R.U b) (R.U (suc (max a b)))))
classifier (K10 a b c) = (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.U (suc b)))))
classifier (K11 a b c) = (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.pi (R.var (fsuc fzero)) (R.U 0)))))
classifier (K12 a b c) = (R.U 1)
classifier (K13 a b c) = (R.pi (R.U a) (R.U 1))
classifier (K14 a b c) = (R.pi (R.U a) (R.pi (R.U b) (R.U 0)))
classifier (K15 a b c) = (R.U (suc a))
classifier (K16 a b c) = (R.pi (R.U a) (R.U (suc a)))
classifier (K17 a b c) = (R.pi (R.U a) (R.pi (R.U b) (R.U (suc a))))
classifier (K18 a b c) = (R.pi (R.U a) (R.pi (R.U b) (R.pi (R.var (fsuc fzero)) (R.U 0))))
classifier (S1 a b c d) = Base.SType a b c
classifier (S2 a b c d) = Telescope.declared-type (Stages.full (Basis.S a b c) fzero)
classifier (S3 a b c d) = Telescope.declared-type (Stages.full (Basis.S a b c) (fsuc fzero))
classifier (S4 a b c d) = Telescope.declared-type (Stages.full (Basis.S a b c) (fsuc (fsuc fzero)))
classifier (S5 a b c d) = Telescope.declared-type (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc fzero))))
classifier (S6 a b c d) = Telescope.declared-type (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))))
classifier (S7 a b c d) = Telescope.declared-type (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
classifier (S8 a b c d) = Telescope.declared-type (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
classifier (S9 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) fzero d)
classifier (S10 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc fzero) d)
classifier (S11 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) d)
classifier (S12 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) d)
classifier (S13 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero d)
classifier (S14 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) d)
classifier (S15 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) d)
classifier (S16 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) d)
classifier (S17 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) d)
classifier (S18 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero d)
classifier (S19 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) d)
classifier (S20 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) d)
classifier (S21 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) d)
classifier (S22 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) d)
classifier (S23 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) d)
classifier (S24 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero d)
classifier (S25 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) d)
classifier (S26 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) d)
classifier (S27 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) d)
classifier (S28 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) d)
classifier (S29 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) d)
classifier (S30 a b c d) = Telescope.declared-type (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) d)

scheme-typed : (Γ : N.Context n) (h : Label) → N.Typ Γ (subject h) (classifier h)
scheme-typed Γ (P1 a b) =
  (N.abstraction (N.universe a) (N.abstraction (N.product (N.lookup-var fzero) (N.universe b)) (N.product (N.lookup-var (fsuc fzero)) (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))))
scheme-typed Γ (P2 a b c) =
  (N.product (N.universe a) (N.product (N.product (N.lookup-var fzero) (N.universe b)) (N.universe c)))
scheme-typed Γ (P3 a b c) =
  (N.abstraction (N.universe a) (N.product (N.product (N.lookup-var fzero) (N.universe b)) (N.universe c)))
scheme-typed Γ (P4 a c) =
  (N.abstraction (N.universe a) (N.universe c))
scheme-typed Γ (P5 a c) =
  (N.product (N.universe a) (N.universe c))
scheme-typed Γ (P6 a b) =
  (N.abstraction (N.universe a) (N.abstraction (N.product (N.lookup-var fzero) (N.universe b)) (N.abstraction (N.lookup-var (fsuc fzero)) (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))))
scheme-typed Γ (P7 a b c) =
  subst (N.Typ Γ (subject (P7 a b c))) (cong (λ r → (R.U (suc r))) (max-suc a)) (N.product (N.universe a) (N.product (N.product (N.lookup-var fzero) (N.universe b)) (N.product (N.lookup-var (fsuc fzero)) (N.universe c))))
scheme-typed Γ (P8 a b c) =
  (N.abstraction (N.universe a) (N.abstraction (N.product (N.lookup-var fzero) (N.universe b)) (N.universe c)))
scheme-typed Γ (P9 a b c) =
  subst (N.Typ Γ (subject (P9 a b c))) (cong (λ r → (R.pi (R.U a) (R.U (suc r)))) (max-suc a)) (N.abstraction (N.universe a) (N.product (N.product (N.lookup-var fzero) (N.universe b)) (N.product (N.lookup-var (fsuc fzero)) (N.universe c))))
scheme-typed Γ (P10 a b c) =
  (N.abstraction (N.universe a) (N.abstraction (N.product (N.lookup-var fzero) (N.universe b)) (N.product (N.lookup-var (fsuc fzero)) (N.universe c))))
scheme-typed Γ (P11 a b c) =
  (N.abstraction (N.universe a) (N.abstraction (N.product (N.lookup-var fzero) (N.universe b)) (N.abstraction (N.lookup-var (fsuc fzero)) (N.universe c))))
scheme-typed Γ (I1 a) =
  (N.abstraction (N.universe a) (N.abstraction (N.lookup-var fzero) (N.lookup-var fzero)))
scheme-typed Γ (I2 a) =
  subst (N.Typ Γ (subject (I2 a))) (cong (λ r → (R.U (max 1 r))) (max-suc a)) (N.product (N.universe a) (N.product (N.lookup-var fzero) (N.lookup-var (fsuc fzero))))
scheme-typed Γ (I3 a) =
  subst (N.Typ Γ (subject (I3 a))) (cong (λ r → (R.pi (R.U a) (R.U r))) (max-suc a)) (N.abstraction (N.universe a) (N.product (N.lookup-var fzero) (N.lookup-var (fsuc fzero))))
scheme-typed Γ (I4 a) =
  (N.abstraction (N.universe a) (N.abstraction (N.lookup-var fzero) (N.lookup-var (fsuc fzero))))
scheme-typed Γ (I5 a b) =
  (N.product (N.universe a) (N.product (N.lookup-var fzero) (N.universe b)))
scheme-typed Γ (I6 a b) =
  (N.abstraction (N.universe a) (N.product (N.lookup-var fzero) (N.universe b)))
scheme-typed Γ (I7 a b) =
  (N.abstraction (N.universe a) (N.abstraction (N.lookup-var fzero) (N.universe b)))
scheme-typed Γ (K1 a b) =
  (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.abstraction (N.lookup-var (fsuc fzero)) (N.abstraction (N.lookup-var (fsuc fzero)) (N.lookup-var (fsuc fzero))))))
scheme-typed Γ (K2 a b) =
  subst (N.Typ Γ (subject (K2 a b))) (cong (λ r → (R.U r)) (cong (λ r → max 1 (max 1 (r))) (max-absorb a b))) (N.product (N.universe a) (N.product (N.universe b) (N.product (N.lookup-var (fsuc fzero)) (N.product (N.lookup-var (fsuc fzero)) (N.lookup-var (fsuc (fsuc (fsuc fzero))))))))
scheme-typed Γ (K3 a b) =
  subst (N.Typ Γ (subject (K3 a b))) (cong (λ r → (R.pi (R.U a) (R.U r))) (cong (λ r → max 1 (r)) (max-absorb a b))) (N.abstraction (N.universe a) (N.product (N.universe b) (N.product (N.lookup-var (fsuc fzero)) (N.product (N.lookup-var (fsuc fzero)) (N.lookup-var (fsuc (fsuc (fsuc fzero))))))))
scheme-typed Γ (K4 a b) =
  subst (N.Typ Γ (subject (K4 a b))) (cong (λ r → (R.pi (R.U a) (R.pi (R.U b) (R.U r)))) (cong (λ r → r) (max-absorb a b))) (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.product (N.lookup-var (fsuc fzero)) (N.product (N.lookup-var (fsuc fzero)) (N.lookup-var (fsuc (fsuc (fsuc fzero))))))))
scheme-typed Γ (K5 a b) =
  (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.abstraction (N.lookup-var (fsuc fzero)) (N.product (N.lookup-var (fsuc fzero)) (N.lookup-var (fsuc (fsuc (fsuc fzero))))))))
scheme-typed Γ (K6 a b) =
  (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.abstraction (N.lookup-var (fsuc fzero)) (N.abstraction (N.lookup-var (fsuc fzero)) (N.lookup-var (fsuc (fsuc (fsuc fzero))))))))
scheme-typed Γ (K7 a b c) =
  (N.product (N.universe a) (N.product (N.universe b) (N.product (N.lookup-var (fsuc fzero)) (N.product (N.lookup-var (fsuc fzero)) (N.universe c)))))
scheme-typed Γ (K8 a b c) =
  (N.abstraction (N.universe a) (N.product (N.universe b) (N.product (N.lookup-var (fsuc fzero)) (N.product (N.lookup-var (fsuc fzero)) (N.universe c)))))
scheme-typed Γ (K9 a b c) =
  (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.product (N.lookup-var (fsuc fzero)) (N.product (N.lookup-var (fsuc fzero)) (N.universe c)))))
scheme-typed Γ (K10 a b c) =
  (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.abstraction (N.lookup-var (fsuc fzero)) (N.product (N.lookup-var (fsuc fzero)) (N.universe c)))))
scheme-typed Γ (K11 a b c) =
  (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.abstraction (N.lookup-var (fsuc fzero)) (N.abstraction (N.lookup-var (fsuc fzero)) (N.universe c)))))
scheme-typed Γ (K12 a b c) =
  (N.product (N.universe a) (N.product (N.universe b) (N.universe c)))
scheme-typed Γ (K13 a b c) =
  (N.abstraction (N.universe a) (N.product (N.universe b) (N.universe c)))
scheme-typed Γ (K14 a b c) =
  (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.universe c)))
scheme-typed Γ (K15 a b c) =
  (N.product (N.universe a) (N.product (N.universe b) (N.product (N.lookup-var (fsuc fzero)) (N.universe c))))
scheme-typed Γ (K16 a b c) =
  (N.abstraction (N.universe a) (N.product (N.universe b) (N.product (N.lookup-var (fsuc fzero)) (N.universe c))))
scheme-typed Γ (K17 a b c) =
  (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.product (N.lookup-var (fsuc fzero)) (N.universe c))))
scheme-typed Γ (K18 a b c) =
  (N.abstraction (N.universe a) (N.abstraction (N.universe b) (N.abstraction (N.lookup-var (fsuc fzero)) (N.universe c))))
scheme-typed Γ (S1 a b c d) =
  Base.S-typed Γ a b c
scheme-typed Γ (S2 a b c d) =
  Telescope.scheme-typed Γ (Stages.full (Basis.S a b c) fzero)
scheme-typed Γ (S3 a b c d) =
  Telescope.scheme-typed Γ (Stages.full (Basis.S a b c) (fsuc fzero))
scheme-typed Γ (S4 a b c d) =
  Telescope.scheme-typed Γ (Stages.full (Basis.S a b c) (fsuc (fsuc fzero)))
scheme-typed Γ (S5 a b c d) =
  Telescope.scheme-typed Γ (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc fzero))))
scheme-typed Γ (S6 a b c d) =
  Telescope.scheme-typed Γ (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))))
scheme-typed Γ (S7 a b c d) =
  Telescope.scheme-typed Γ (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
scheme-typed Γ (S8 a b c d) =
  Telescope.scheme-typed Γ (Stages.full (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
scheme-typed Γ (S9 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) fzero d)
scheme-typed Γ (S10 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc fzero) d)
scheme-typed Γ (S11 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) d)
scheme-typed Γ (S12 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) d)
scheme-typed Γ (S13 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) fzero d)
scheme-typed Γ (S14 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) d)
scheme-typed Γ (S15 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) d)
scheme-typed Γ (S16 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) d)
scheme-typed Γ (S17 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) d)
scheme-typed Γ (S18 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero d)
scheme-typed Γ (S19 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) d)
scheme-typed Γ (S20 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) d)
scheme-typed Γ (S21 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) d)
scheme-typed Γ (S22 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) d)
scheme-typed Γ (S23 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) d)
scheme-typed Γ (S24 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero d)
scheme-typed Γ (S25 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) d)
scheme-typed Γ (S26 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) d)
scheme-typed Γ (S27 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) d)
scheme-typed Γ (S28 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) d)
scheme-typed Γ (S29 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) d)
scheme-typed Γ (S30 a b c d) =
  Telescope.scheme-typed Γ (Stages.sort-tail (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) d)

vocabulary : H.Vocabulary
vocabulary = record
  { Label = Label
  ; subject = subject
  ; classifier = classifier
  ; atom-typed = scheme-typed N.empty
  }
module Theory = H.Theory vocabulary
