{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicRules where

-- The four intrinsic sorts retain complete source data and explicit finite
-- expansion/typing certificates. All 128 methods are fixed first-order rules.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import ChurchRuleNotation
import CombinatoryExpansionRules as E
import CombinatoryEqualityRules as Equality
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; tag; fields1; fields2; fields3; univ; atom; variable-code; app)
open import CombinatoryReadbackRules using (product)
private variable n : Nat

fields4 : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
fields4 a b c d = R.node a (fields3 b c d)
application : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
application a b D F f x = tag 3 (R.node a (R.node b (fields4 D F f x)))
context-extend : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
context-extend g r d = R.node (fields2 r d) g
expanded context-expanded images-expanded coherent coherent-images : R.Pattern n → R.Pattern n → R.Pattern n
expanded t T = tag 26 (fields2 t T)
context-expanded g d = tag 27 (fields2 g d)
images-expanded e s = tag 28 (fields2 e s)
coherent g t = tag 29 (fields2 g t)
coherent-images g e = tag 33 (fields2 g e)
good : R.Pattern n → R.Pattern n
good g = tag 30 (fields1 g)
form sub : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
form g r d = tag 31 (fields3 g r d)
sub g d e = tag 34 (fields3 g d e)
has : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
has g t r d = tag 32 (fields4 g t r d)

new-schemas : Tuple R.Rule 19
new-schemas =
  R.rule 1 0 (λ ()) (expanded (univ v0) (univ v0)) ∷
  R.rule 2 1 (lookup (Equality.head v0 v1 ∷ [])) (expanded (atom v0) v1) ∷
  R.rule 1 0 (λ ()) (expanded (variable-code v0) (variable-code v0)) ∷
  R.rule 8 2 (lookup (expanded v4 v6 ∷ expanded v5 v7 ∷ [])) (expanded (application v0 v1 v2 v3 v4 v5) (app v6 v7)) ∷
  R.rule 0 0 (λ ()) (context-expanded R.leaf R.leaf) ∷
  R.rule 5 2 (lookup (context-expanded v0 v3 ∷ expanded v2 v4 ∷ [])) (context-expanded (context-extend v0 v1 v2) (R.node v4 v3)) ∷
  R.rule 0 0 (λ ()) (images-expanded R.leaf R.leaf) ∷
  R.rule 4 2 (lookup (expanded v0 v2 ∷ images-expanded v1 v3 ∷ [])) (images-expanded (R.node v0 v1) (R.node v2 v3)) ∷
  R.rule 2 0 (λ ()) (coherent v0 (univ v1)) ∷
  R.rule 2 0 (λ ()) (coherent v0 (atom v1)) ∷
  R.rule 2 0 (λ ()) (coherent v0 (variable-code v1)) ∷
  R.rule 12 13 (lookup (coherent v0 v3 ∷ coherent v0 v4 ∷ coherent v0 v5 ∷ coherent v0 v6 ∷ expanded v3 v7 ∷ expanded v4 v8 ∷ expanded v5 v9 ∷ expanded v6 v10 ∷ E.renamed E.shift-env v8 v11 ∷ E.typed v0 v7 (univ v1) ∷ E.typed v0 v8 (product v7 (univ v2)) ∷ E.typed v0 v9 (product v7 (app v11 (variable-code R.leaf))) ∷ E.typed v0 v10 v7 ∷ [])) (coherent v0 (application v1 v2 v3 v4 v5 v6)) ∷
  R.rule 0 0 (λ ()) (good R.leaf) ∷
  R.rule 5 5 (lookup (good v0 ∷ context-expanded v0 v3 ∷ coherent v3 v2 ∷ expanded v2 v4 ∷ E.typed v3 v4 (univ v1) ∷ [])) (good (context-extend v0 v1 v2)) ∷
  R.rule 5 5 (lookup (good v0 ∷ context-expanded v0 v3 ∷ coherent v3 v2 ∷ expanded v2 v4 ∷ E.typed v3 v4 (univ v1) ∷ [])) (form v0 v1 v2) ∷
  R.rule 7 6 (lookup (form v0 v2 v3 ∷ context-expanded v0 v4 ∷ coherent v4 v1 ∷ expanded v1 v5 ∷ expanded v3 v6 ∷ E.typed v4 v5 v6 ∷ [])) (has v0 v1 v2 v3) ∷
  R.rule 1 0 (λ ()) (coherent-images v0 R.leaf) ∷
  R.rule 3 2 (lookup (coherent v0 v1 ∷ coherent-images v0 v2 ∷ [])) (coherent-images v0 (R.node v1 v2)) ∷
  R.rule 6 7 (lookup (good v0 ∷ good v1 ∷ context-expanded v0 v3 ∷ context-expanded v1 v4 ∷ coherent-images v3 v2 ∷ images-expanded v2 v5 ∷ E.typed-sub v3 v4 v5 ∷ [])) (sub v0 v1 v2) ∷ []

schemas : Tuple R.Rule 128
schemas = Extension.append E.schemas new-schemas
rules : Fin 128 → R.Rule
rules = lookup schemas

run-expand-universe : Extension.Action rules (R.rule 1 0 (λ ()) (expanded (univ v0) (univ v0)))
run-expand-universe = R.apply (Extension.right 109 fzero)

run-expand-atom : Extension.Action rules (R.rule 2 1 (lookup (Equality.head v0 v1 ∷ [])) (expanded (atom v0) v1))
run-expand-atom = R.apply (Extension.right 109 (fsuc fzero))

run-expand-free : Extension.Action rules (R.rule 1 0 (λ ()) (expanded (variable-code v0) (variable-code v0)))
run-expand-free = R.apply (Extension.right 109 (fsuc (fsuc fzero)))

run-expand-application : Extension.Action rules (R.rule 8 2 (lookup (expanded v4 v6 ∷ expanded v5 v7 ∷ [])) (expanded (application v0 v1 v2 v3 v4 v5) (app v6 v7)))
run-expand-application = R.apply (Extension.right 109 (fsuc (fsuc (fsuc fzero))))

run-context-empty : Extension.Action rules (R.rule 0 0 (λ ()) (context-expanded R.leaf R.leaf))
run-context-empty = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc fzero)))))

run-context-extend : Extension.Action rules (R.rule 5 2 (lookup (context-expanded v0 v3 ∷ expanded v2 v4 ∷ [])) (context-expanded (context-extend v0 v1 v2) (R.node v4 v3)))
run-context-extend = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))

run-images-empty : Extension.Action rules (R.rule 0 0 (λ ()) (images-expanded R.leaf R.leaf))
run-images-empty = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))

run-images-cons : Extension.Action rules (R.rule 4 2 (lookup (expanded v0 v2 ∷ images-expanded v1 v3 ∷ [])) (images-expanded (R.node v0 v1) (R.node v2 v3)))
run-images-cons = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))

run-coherent-universe : Extension.Action rules (R.rule 2 0 (λ ()) (coherent v0 (univ v1)))
run-coherent-universe = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))

run-coherent-atom : Extension.Action rules (R.rule 2 0 (λ ()) (coherent v0 (atom v1)))
run-coherent-atom = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))

run-coherent-free : Extension.Action rules (R.rule 2 0 (λ ()) (coherent v0 (variable-code v1)))
run-coherent-free = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))

run-coherent-application : Extension.Action rules (R.rule 12 13 (lookup (coherent v0 v3 ∷ coherent v0 v4 ∷ coherent v0 v5 ∷ coherent v0 v6 ∷ expanded v3 v7 ∷ expanded v4 v8 ∷ expanded v5 v9 ∷ expanded v6 v10 ∷ E.renamed E.shift-env v8 v11 ∷ E.typed v0 v7 (univ v1) ∷ E.typed v0 v8 (product v7 (univ v2)) ∷ E.typed v0 v9 (product v7 (app v11 (variable-code R.leaf))) ∷ E.typed v0 v10 v7 ∷ [])) (coherent v0 (application v1 v2 v3 v4 v5 v6)))
run-coherent-application = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))

run-good-empty : Extension.Action rules (R.rule 0 0 (λ ()) (good R.leaf))
run-good-empty = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))

run-good-extend : Extension.Action rules (R.rule 5 5 (lookup (good v0 ∷ context-expanded v0 v3 ∷ coherent v3 v2 ∷ expanded v2 v4 ∷ E.typed v3 v4 (univ v1) ∷ [])) (good (context-extend v0 v1 v2)))
run-good-extend = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))

run-form : Extension.Action rules (R.rule 5 5 (lookup (good v0 ∷ context-expanded v0 v3 ∷ coherent v3 v2 ∷ expanded v2 v4 ∷ E.typed v3 v4 (univ v1) ∷ [])) (form v0 v1 v2))
run-form = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))

run-has : Extension.Action rules (R.rule 7 6 (lookup (form v0 v2 v3 ∷ context-expanded v0 v4 ∷ coherent v4 v1 ∷ expanded v1 v5 ∷ expanded v3 v6 ∷ E.typed v4 v5 v6 ∷ [])) (has v0 v1 v2 v3))
run-has = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))

run-coherent-images-empty : Extension.Action rules (R.rule 1 0 (λ ()) (coherent-images v0 R.leaf))
run-coherent-images-empty = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))

run-coherent-images-cons : Extension.Action rules (R.rule 3 2 (lookup (coherent v0 v1 ∷ coherent-images v0 v2 ∷ [])) (coherent-images v0 (R.node v1 v2)))
run-coherent-images-cons = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))

run-sub : Extension.Action rules (R.rule 6 7 (lookup (good v0 ∷ good v1 ∷ context-expanded v0 v3 ∷ context-expanded v1 v4 ∷ coherent-images v3 v2 ∷ images-expanded v2 v5 ∷ E.typed-sub v3 v4 v5 ∷ [])) (sub v0 v1 v2))
run-sub = R.apply (Extension.right 109 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))

