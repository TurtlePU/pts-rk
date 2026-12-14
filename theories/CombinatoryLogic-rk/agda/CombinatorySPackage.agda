{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySPackage where
open import PTSPrelude
open import Cubical.Data.Maybe using (just)
open import FiniteSyntax using (Fin; fzero; fsuc)
import StrongCombinatory as C
import CatalogueBasis as B
import CatalogueStages as St
import CombinatoryPrefixReannotation as P
import CombinatoryTypedPackages as Q
import SCanonical as SC
import CombinatoryPackageStructure as Structure
import CombinatoryPackagePositions as Pos
import CombinatoryClassifiers as Classifiers
open import SGuardIrrelevance using (guards-prop)

at5 : Fin 7
at5 = fsuc (fsuc (fsuc (fsuc (fsuc fzero))))

raw-package : (h : B.Atom) (g : C.ClassifierGuard h)
  → Fin (suc (St.arity h)) → Q.Package C.empty
raw-package h g e = Q.from (C.Catalogue.prefix (C.Catalogue.fixed h g) e)
  (C.Catalogue.remaining (C.Catalogue.fixed h g) (C.Catalogue.tail h g) e)

raw-indexed : (h : B.Atom) (e : Fin (suc (St.arity h)))
  → Q.at (P.original-type h) (St.index e) ≡ just (raw-package h (Classifiers.canonical h) e)
raw-indexed h e = Pos.indexed-at (P.original-type h) e

module Generic (a b c : Nat) where
  literal : C.Template.Guards a b c → Q.Package C.empty
  literal (pB , pC , pCx , pCw , pG , pD , pDx) =
    Q.from (C.Catalogue.step (C.U a) (C.Catalogue.step (C.Template.BCode a b c)
      (C.Catalogue.step T.CCode (C.Catalogue.step T.F (C.Catalogue.step T.G C.Catalogue.done)))))
      (C.Pi T.A₇ T.body)
    where module T = C.Template.Six a b c pB pC pCx pCw pG pD pDx

  raw : C.Template.Guards a b c → Q.Package C.empty
  raw g = raw-package (B.S a b c) g at5

  raw-literal : (g : C.Template.Guards a b c) → raw g ≡ literal g
  raw-literal (pB , pC , pCx , pCw , pG , pD , pDx) =
    Structure.Five.path {Γ = C.empty} {a = zero} {b = suc a}
      {c = max (suc a) (suc b)} {d = max (suc a) (max (suc b) c)}
      {e = max (suc a) b} {n = 1} {r = c} {rs = a St.∷ St.[]} (C.U a) (C.Template.BCode a b c) T.CCode T.F T.G
      (C.Catalogue.step T.A₇ C.Catalogue.done) T.body
    where module T = C.Template.Six a b c pB pC pCx pCw pG pD pDx

  align : (p q : C.Template.Guards a b c) → raw p ≡ literal q
  align p q = cong raw (guards-prop a b c p q) ∙ raw-literal q

module Five (a b c : Nat) where
  private module G = Generic a b c
  private module Guard = SC.Canonical a b c
  telescope : C.Catalogue.Telescope C.empty
    (0 St.∷ suc a St.∷ max (suc a) (suc b) St.∷ max (suc a) (max (suc b) c) St.∷ max (suc a) b St.∷ St.[])
  telescope = Q.telescope (G.literal (Guard.pB , Guard.pC , Guard.pCx , Guard.pCw , Guard.pG , Guard.pD , Guard.pDx))
  package : Q.Package C.empty
  package = G.literal (Guard.pB , Guard.pC , Guard.pCx , Guard.pCw , Guard.pG , Guard.pD , Guard.pDx)
  at-raw : Q.at (P.original-type (B.S a b c)) (St.index at5) ≡ just (raw-package (B.S a b c) (Classifiers.canonical (B.S a b c)) at5)
  at-raw = raw-indexed (B.S a b c) at5
  just-cong : {x y : Q.Package C.empty} → x ≡ y → just x ≡ just y
  just-cong p = cong just p
  at-path : Q.at (P.original-type (B.S a b c)) (St.index at5) ≡ just package
  at-path = at-raw ∙ just-cong (G.align (Classifiers.canonical (B.S a b c)) (Guard.pB , Guard.pC , Guard.pCx , Guard.pCw , Guard.pG , Guard.pD , Guard.pDx))
