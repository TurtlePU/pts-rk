{-# OPTIONS --cubical --safe --guardedness #-}
module NativeCompactCatalogue where

-- The literal 61 numerical families: exactly the reference catalogue
-- without P4/P5/K12/K13/K14. No proof or source term is an atom parameter.
open import PTSPrelude
import NativeLiteralCatalogue as Full
import NativeApplicativeHilbert as H
import NativeTyping as N

data Label : Set where
  P1 : Nat → Nat → Label
  P2 : Nat → Nat → Nat → Label
  P3 : Nat → Nat → Nat → Label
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

embed : Label → Full.Label
embed (P1 a b) = Full.P1 a b
embed (P2 a b c) = Full.P2 a b c
embed (P3 a b c) = Full.P3 a b c
embed (P6 a b) = Full.P6 a b
embed (P7 a b c) = Full.P7 a b c
embed (P8 a b c) = Full.P8 a b c
embed (P9 a b c) = Full.P9 a b c
embed (P10 a b c) = Full.P10 a b c
embed (P11 a b c) = Full.P11 a b c
embed (I1 a) = Full.I1 a
embed (I2 a) = Full.I2 a
embed (I3 a) = Full.I3 a
embed (I4 a) = Full.I4 a
embed (I5 a b) = Full.I5 a b
embed (I6 a b) = Full.I6 a b
embed (I7 a b) = Full.I7 a b
embed (K1 a b) = Full.K1 a b
embed (K2 a b) = Full.K2 a b
embed (K3 a b) = Full.K3 a b
embed (K4 a b) = Full.K4 a b
embed (K5 a b) = Full.K5 a b
embed (K6 a b) = Full.K6 a b
embed (K7 a b c) = Full.K7 a b c
embed (K8 a b c) = Full.K8 a b c
embed (K9 a b c) = Full.K9 a b c
embed (K10 a b c) = Full.K10 a b c
embed (K11 a b c) = Full.K11 a b c
embed (K15 a b c) = Full.K15 a b c
embed (K16 a b c) = Full.K16 a b c
embed (K17 a b c) = Full.K17 a b c
embed (K18 a b c) = Full.K18 a b c
embed (S1 a b c d) = Full.S1 a b c d
embed (S2 a b c d) = Full.S2 a b c d
embed (S3 a b c d) = Full.S3 a b c d
embed (S4 a b c d) = Full.S4 a b c d
embed (S5 a b c d) = Full.S5 a b c d
embed (S6 a b c d) = Full.S6 a b c d
embed (S7 a b c d) = Full.S7 a b c d
embed (S8 a b c d) = Full.S8 a b c d
embed (S9 a b c d) = Full.S9 a b c d
embed (S10 a b c d) = Full.S10 a b c d
embed (S11 a b c d) = Full.S11 a b c d
embed (S12 a b c d) = Full.S12 a b c d
embed (S13 a b c d) = Full.S13 a b c d
embed (S14 a b c d) = Full.S14 a b c d
embed (S15 a b c d) = Full.S15 a b c d
embed (S16 a b c d) = Full.S16 a b c d
embed (S17 a b c d) = Full.S17 a b c d
embed (S18 a b c d) = Full.S18 a b c d
embed (S19 a b c d) = Full.S19 a b c d
embed (S20 a b c d) = Full.S20 a b c d
embed (S21 a b c d) = Full.S21 a b c d
embed (S22 a b c d) = Full.S22 a b c d
embed (S23 a b c d) = Full.S23 a b c d
embed (S24 a b c d) = Full.S24 a b c d
embed (S25 a b c d) = Full.S25 a b c d
embed (S26 a b c d) = Full.S26 a b c d
embed (S27 a b c d) = Full.S27 a b c d
embed (S28 a b c d) = Full.S28 a b c d
embed (S29 a b c d) = Full.S29 a b c d
embed (S30 a b c d) = Full.S30 a b c d

subject : Label → N.Term zero
subject h = Full.subject (embed h)
classifier : Label → N.Term zero
classifier h = Full.classifier (embed h)
atom-typed : (h : Label) → N.Typ N.empty (subject h) (classifier h)
atom-typed h = Full.scheme-typed N.empty (embed h)
vocabulary : H.Vocabulary
vocabulary = record { Label = Label ; subject = subject ; classifier = classifier ; atom-typed = atom-typed }
module Theory = H.Theory vocabulary
