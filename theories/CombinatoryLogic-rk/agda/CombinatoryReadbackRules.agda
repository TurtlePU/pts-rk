{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryReadbackRules where
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import ChurchRuleSyntax as R
import ChurchRuleExtension as E
import CombinatoryDataTree as D
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralReadback as L
import CombinatoryImageRules as Images
open Images using (Tuple; []; _∷_; lookup; two; fields2; tag; univ; variable-code; app; image)
private variable n : Nat

private
  v0 : R.Pattern (suc n)
  v0 = R.free fzero
  v1 : R.Pattern (suc (suc n))
  v1 = R.free (fsuc fzero)
  v2 : R.Pattern (suc (suc (suc n)))
  v2 = R.free (fsuc (fsuc fzero))
  v3 : R.Pattern (suc (suc (suc (suc n))))
  v3 = R.free (fsuc (fsuc (fsuc fzero)))
  v4 : R.Pattern (suc (suc (suc (suc (suc n)))))
  v4 = R.free (fsuc (fsuc (fsuc (fsuc fzero))))
  v5 : R.Pattern (suc (suc (suc (suc (suc (suc n))))))
  v5 = R.free (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
  v6 : R.Pattern (suc (suc (suc (suc (suc (suc (suc n)))))))
  v6 = R.free (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))

three : {P : Fin 3 → Set} → P fzero → P (fsuc fzero) → P (fsuc (fsuc fzero)) → (i : Fin 3) → P i
three {P} p q r i = St.fin-cases P i p (two q r)

reads : R.Pattern n → R.Pattern n → R.Pattern n
reads t F = tag 6 (fields2 t F)
function product : R.Pattern n → R.Pattern n → R.Pattern n
function A b = tag 4 (fields2 A b)
product A B = tag 5 (fields2 A B)
product-atom : R.Pattern n → R.Pattern n → R.Pattern n
product-atom a b = Images.atom (tag 1 (fields2 a b))

judgment : D.Tree → D.Tree → D.Tree
judgment t F = D.tag 6 (D.field2 t F)

new-schemas : Tuple R.Rule 5
new-schemas =
  R.rule 1 0 (λ ()) (reads (univ v0) (univ v0)) ∷
  R.rule 1 0 (λ ()) (reads (variable-code v0) (variable-code v0)) ∷
  R.rule 4 2 (lookup (reads v0 v2 ∷ reads v1 v3 ∷ [])) (reads (app v0 v1) (app v2 v3)) ∷
  R.rule 5 3 (lookup (image v0 v1 v2 ∷ reads v0 v3 ∷ reads v2 v4 ∷ []))
    (reads v1 (function v3 v4)) ∷
  R.rule 7 3 (lookup (image v2 v3 v4 ∷ reads v2 v5 ∷ reads v4 v6 ∷ []))
    (reads (app (app (product-atom v0 v1) v2) v3) (product v5 v6)) ∷ []

schemas : Tuple R.Rule 12
schemas = E.append Images.schemas new-schemas
rules : Fin 12 → R.Rule
rules = lookup schemas

image-proof : {A f : P.Code n} {b : P.Code (suc n)} → P.Image A f b
  → R.Derivation rules (Images.image-judgment (D.literal A) (D.literal f) (D.literal b))
image-proof p = E.extend Images.schemas new-schemas (Images.represented p)

represented : {t : P.Code n} {F : L.Shape n} → L.Reads t F
  → R.Derivation rules (judgment (D.literal t) (L.shape F))
represented (L.universe r) = R.apply (E.right 7 fzero) (lookup (D.number r ∷ [])) (λ ())
represented (L.variable-term i) = R.apply (E.right 7 (fsuc fzero)) (lookup (D.number (St.index i) ∷ [])) (λ ())
represented (L.application {f} {x} {F} {X} p q) = R.apply (E.right 7 (fsuc (fsuc fzero)))
  (lookup (D.literal f ∷ D.literal x ∷ L.shape F ∷ L.shape X ∷ [])) (two (represented p) (represented q))
represented (L.function {A} {f} {b} {D} {B} im p q) = R.apply (E.right 7 (fsuc (fsuc (fsuc fzero))))
  (lookup (D.literal A ∷ D.literal f ∷ D.literal b ∷ L.shape D ∷ L.shape B ∷ []))
  (three (image-proof im) (represented p) (represented q))
represented (L.product a b {A} {f} {t} {D} {B} im p q) = R.apply (E.right 7 (fsuc (fsuc (fsuc (fsuc fzero)))))
  (lookup (D.number a ∷ D.number b ∷ D.literal A ∷ D.literal f ∷ D.literal t ∷ L.shape D ∷ L.shape B ∷ []))
  (three (image-proof im) (represented p) (represented q))
