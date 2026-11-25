{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryIntrinsicEqualityRules where

-- Seven additional fixed schemas retain the complete annotated endpoints.
-- The existing128 schemas remain byte-for-byte as an initial subtable.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import ChurchRuleNotation
import CombinatoryIntrinsicRules as I
import CombinatoryExpansionRules as E
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; tag; fields2; fields3)
private variable n : Nat

images context : R.Pattern n → R.Pattern n → R.Pattern n
images s t = tag 35 (fields2 s t)
context g d = tag 36 (fields2 g d)
type : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
type g a d b e = tag 37 (fields3 g (fields2 a d) (fields2 b e))
term : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
term g t a d u b e = tag 38 (fields3 g (fields3 t a d) (fields3 u b e))
substitution : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
substitution g d s t = tag 39 (I.fields4 g d s t)

new-schemas : Tuple R.Rule 7
new-schemas =
  R.rule 0 0 (λ ()) (images R.leaf R.leaf) ∷
  R.rule 6 4 (lookup (I.expanded v0 v4 ∷ I.expanded v1 v5 ∷ E.equal v4 v5 ∷ images v2 v3 ∷ [])) (images (R.node v0 v2) (R.node v1 v3)) ∷
  R.rule 0 0 (λ ()) (context R.leaf R.leaf) ∷
  R.rule 7 6 (lookup (context v0 v1 ∷ I.form v0 v2 v3 ∷ I.form v1 v2 v4 ∷ I.expanded v3 v5 ∷ I.expanded v4 v6 ∷ E.equal v5 v6 ∷ [])) (context (I.context-extend v0 v2 v3) (I.context-extend v1 v2 v4)) ∷
  R.rule 7 5 (lookup (I.form v0 v1 v2 ∷ I.form v0 v3 v4 ∷ I.expanded v2 v5 ∷ I.expanded v4 v6 ∷ E.equal v5 v6 ∷ [])) (type v0 v1 v2 v3 v4) ∷
  R.rule 9 5 (lookup (I.has v0 v1 v2 v3 ∷ I.has v0 v4 v5 v6 ∷ I.expanded v1 v7 ∷ I.expanded v4 v8 ∷ E.equal v7 v8 ∷ [])) (term v0 v1 v2 v3 v4 v5 v6) ∷
  R.rule 4 3 (lookup (I.sub v0 v1 v2 ∷ I.sub v0 v1 v3 ∷ images v2 v3 ∷ [])) (substitution v0 v1 v2 v3) ∷ []

schemas : Tuple R.Rule 135
schemas = Extension.append I.schemas new-schemas
rules : Fin 135 → R.Rule
rules = lookup schemas

run-images-empty : Extension.Action rules (R.rule 0 0 (λ ()) (images R.leaf R.leaf))
run-images-empty = R.apply (Extension.right 128 fzero)

run-images-cons : Extension.Action rules (R.rule 6 4 (lookup (I.expanded v0 v4 ∷ I.expanded v1 v5 ∷ E.equal v4 v5 ∷ images v2 v3 ∷ [])) (images (R.node v0 v2) (R.node v1 v3)))
run-images-cons = R.apply (Extension.right 128 (fsuc fzero))

run-context-empty : Extension.Action rules (R.rule 0 0 (λ ()) (context R.leaf R.leaf))
run-context-empty = R.apply (Extension.right 128 (fsuc (fsuc fzero)))

run-context-extend : Extension.Action rules (R.rule 7 6 (lookup (context v0 v1 ∷ I.form v0 v2 v3 ∷ I.form v1 v2 v4 ∷ I.expanded v3 v5 ∷ I.expanded v4 v6 ∷ E.equal v5 v6 ∷ [])) (context (I.context-extend v0 v2 v3) (I.context-extend v1 v2 v4)))
run-context-extend = R.apply (Extension.right 128 (fsuc (fsuc (fsuc fzero))))

run-type : Extension.Action rules (R.rule 7 5 (lookup (I.form v0 v1 v2 ∷ I.form v0 v3 v4 ∷ I.expanded v2 v5 ∷ I.expanded v4 v6 ∷ E.equal v5 v6 ∷ [])) (type v0 v1 v2 v3 v4))
run-type = R.apply (Extension.right 128 (fsuc (fsuc (fsuc (fsuc fzero)))))

run-term : Extension.Action rules (R.rule 9 5 (lookup (I.has v0 v1 v2 v3 ∷ I.has v0 v4 v5 v6 ∷ I.expanded v1 v7 ∷ I.expanded v4 v8 ∷ E.equal v7 v8 ∷ [])) (term v0 v1 v2 v3 v4 v5 v6))
run-term = R.apply (Extension.right 128 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))

run-substitution : Extension.Action rules (R.rule 4 3 (lookup (I.sub v0 v1 v2 ∷ I.sub v0 v1 v3 ∷ images v2 v3 ∷ [])) (substitution v0 v1 v2 v3))
run-substitution = R.apply (Extension.right 128 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))

