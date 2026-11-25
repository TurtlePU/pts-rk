{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAtomTargets where

-- The explicit classifier child is constrained to the exact old literal.
-- No alternative type or additional source equation is admitted.
open import PTSPrelude
import StrongCombinatory as C

module K (a b : Nat) where
  exact : (D : C.Ty C.empty (C.kRank a b)) → C.KClassifier a b D → D ≡ C.KType a b
  exact D C.k-classifier = refl
  canonical : (D : C.Ty C.empty (C.kRank a b)) (c : C.KClassifier a b D)
    → C.K-typed a b D c ≡ C.K-atom a b
  canonical D C.k-classifier = refl

module P (a b : Nat) where
  exact : (D : C.Ty C.empty (suc (suc a))) → C.PClassifier a b D → D ≡ C.PType a b
  exact D C.p-classifier = refl
  canonical : (D : C.Ty C.empty (suc (suc a))) (c : C.PClassifier a b D)
    → C.P-typed a b D c ≡ C.P-atom a b
  canonical D C.p-classifier = refl

module S (a b c : Nat) (guards : C.Template.Guards a b c) where
  exact : (D : C.Ty C.empty (C.sRank a b c))
    → C.SClassifier a b c guards D → D ≡ C.Template.typeOfS a b c guards
  exact D C.s-classifier = refl
  canonical : (D : C.Ty C.empty (C.sRank a b c)) (target : C.SClassifier a b c guards D)
    → C.S-typed a b c guards D target ≡ C.S-guarded a b c guards
  canonical D C.s-classifier = refl
  public-type : C.tyOf (C.S-guarded a b c guards)
    ≡ (C.sRank a b c , C.Template.typeOfS a b c guards)
  public-type = refl
