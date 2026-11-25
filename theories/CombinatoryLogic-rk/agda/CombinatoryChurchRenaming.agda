{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryChurchRenaming where

open import PTSPrelude
open import FiniteSyntax using (Fin)
open import BinderFreeCore using (Ty; ι; _⇒_)
import CatalogueBasis as Basis
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryPrefixReannotation as Prefix
import CombinatoryPureRenaming as Rename
import CombinatoryChurchEncoding as C
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

simple : (ρ : Fin m → Fin n) (D : Ty) (o : Fin m)
  → T.rename ρ (C.simple D o) ≡ C.simple D (ρ o)
simple ρ ι o = refl
simple ρ (D ⇒ E) o = Rename.annotated ρ (Prefix.original (Basis.P (C.order D) (C.order E)))
    (Prefix.snoc (Prefix.snoc Prefix.empty (C.simple D o)) (C.family D E o))
  ∙ cong₂ (λ d f → Prefix.annotated (Prefix.original (Basis.P (C.order D) (C.order E)))
      (Prefix.snoc (Prefix.snoc Prefix.empty d) f)) (simple ρ D o) family
  where
  family : T.rename ρ (C.family D E o) ≡ C.family D E (ρ o)
  family = Rename.constant ρ zero (C.order D) (T.universe (C.order E)) (C.simple D o) (C.simple E o)
    ∙ cong₂ (λ d e → Bracket.constant zero (C.order D) (T.universe (C.order E)) d e)
      (simple ρ D o) (simple ρ E o)

family : (ρ : Fin m → Fin n) (D E : Ty) (o : Fin m)
  → T.rename ρ (C.family D E o) ≡ C.family D E (ρ o)
family ρ D E o = Rename.constant ρ zero (C.order D)
    (T.universe (C.order E)) (C.simple D o) (C.simple E o)
  ∙ cong₂ (λ d e → Bracket.constant zero (C.order D) (T.universe (C.order E)) d e)
    (simple ρ D o) (simple ρ E o)
