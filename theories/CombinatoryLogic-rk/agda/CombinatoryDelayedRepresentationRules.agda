{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedRepresentationRules where

-- Explicit finite expansion and typed equality reflection certificates.
-- This is a schema table, not an assertion that arbitrary native inhabitants
-- are scoped. Scoped soundness and derivation compilation are separate.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import ChurchRuleNotation
open import CombinatoryDelayedPatterns
import CombinatoryDelayedPointRules as Points
import CombinatoryIntrinsicRules as Old
import CombinatoryIntrinsicEqualityRules as Reference
import CombinatoryExpansionRules as E
import CombinatoryImageRules as Image
import CombinatoryReadbackRules as Read
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; tag; fields2; fields3)
private variable n : Nat

expanded-context expanded-type expanded-term expanded-sub shift-images identity-images equal-images
  : R.Pattern n → R.Pattern n → R.Pattern n
expanded-context g d = tag 48 (fields2 g d)
expanded-type a t = tag 49 (fields2 a t)
expanded-term a t = tag 50 (fields2 a t)
expanded-sub s t = tag 51 (fields2 s t)
shift-images s t = tag 52 (fields2 s t)
identity-images g s = tag 53 (fields2 g s)
equal-images s t = tag 55 (fields2 s t)
map-images : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
map-images s t u = tag 54 (fields3 s t u)

context-base-schema : R.Rule
context-base-schema = R.rule 2 1 (lookup (Old.context-expanded v0 v1 ∷ [])) (expanded-context (base-context v0) v1)

context-extend-schema : R.Rule
context-extend-schema = R.rule 5 2 (lookup (expanded-context v0 v3 ∷ expanded-type v2 v4 ∷ [])) (expanded-context (extend v0 v1 v2) (R.node v4 v3))

type-base-schema : R.Rule
type-base-schema = R.rule 2 1 (lookup (Old.expanded v0 v1 ∷ [])) (expanded-type (base-type v0) v1)

type-universe-schema : R.Rule
type-universe-schema = R.rule 1 0 (λ ()) (expanded-type (universe-type v0) (Image.univ v0))

type-product-schema : R.Rule
type-product-schema = R.rule 6 2 (lookup (expanded-type v2 v4 ∷ expanded-type v3 v5 ∷ [])) (expanded-type (product v0 v1 v2 v3) (Read.product v4 v5))

type-decode-schema : R.Rule
type-decode-schema = R.rule 3 1 (lookup (expanded-term v1 v2 ∷ [])) (expanded-type (decode v0 v1) v2)

type-action-schema : R.Rule
type-action-schema = R.rule 6 3 (lookup (expanded-type v1 v3 ∷ expanded-sub v2 v4 ∷ E.replaced (E.tuple-env v4) v3 v5 ∷ [])) (expanded-type (type-action v0 v1 v2) v5)

term-base-schema : R.Rule
term-base-schema = R.rule 2 1 (lookup (Old.expanded v0 v1 ∷ [])) (expanded-term (base-term v0) v1)

term-universe-schema : R.Rule
term-universe-schema = R.rule 1 0 (λ ()) (expanded-term (universe-term v0) (Image.univ v0))

term-newest-schema : R.Rule
term-newest-schema = R.rule 0 0 (λ ()) (expanded-term newest (Image.variable-code R.leaf))

term-application-schema : R.Rule
term-application-schema = R.rule 8 2 (lookup (expanded-term v4 v6 ∷ expanded-term v5 v7 ∷ [])) (expanded-term (application v0 v1 v2 v3 v4 v5) (Image.app v6 v7))

term-action-schema : R.Rule
term-action-schema = R.rule 6 3 (lookup (expanded-term v1 v3 ∷ expanded-sub v2 v4 ∷ E.replaced (E.tuple-env v4) v3 v5 ∷ [])) (expanded-term (term-action v0 v1 v2) v5)

sub-base-schema : R.Rule
sub-base-schema = R.rule 2 1 (lookup (Old.images-expanded v0 v1 ∷ [])) (expanded-sub (base-sub v0) v1)

sub-empty-schema : R.Rule
sub-empty-schema = R.rule 1 0 (λ ()) (expanded-sub (empty-sub v0) R.leaf)

sub-identity-schema : R.Rule
sub-identity-schema = R.rule 3 2 (lookup (expanded-context v0 v1 ∷ identity-images v1 v2 ∷ [])) (expanded-sub (identity-sub v0) v2)

sub-weakening-schema : R.Rule
sub-weakening-schema = R.rule 6 3 (lookup (expanded-context v0 v3 ∷ identity-images v3 v4 ∷ shift-images v4 v5 ∷ [])) (expanded-sub (weakening v0 v1 v2) v5)

sub-pair-schema : R.Rule
sub-pair-schema = R.rule 6 2 (lookup (expanded-sub v2 v4 ∷ expanded-term v3 v5 ∷ [])) (expanded-sub (pair v0 v1 v2 v3) (R.node v5 v4))

sub-compose-schema : R.Rule
sub-compose-schema = R.rule 6 3 (lookup (expanded-sub v1 v3 ∷ expanded-sub v2 v4 ∷ map-images v3 v4 v5 ∷ [])) (expanded-sub (compose v0 v1 v2) v5)

shift-empty-schema : R.Rule
shift-empty-schema = R.rule 0 0 (λ ()) (shift-images R.leaf R.leaf)

shift-cons-schema : R.Rule
shift-cons-schema = R.rule 4 2 (lookup (E.renamed E.shift-env v0 v2 ∷ shift-images v1 v3 ∷ [])) (shift-images (R.node v0 v1) (R.node v2 v3))

identity-empty-schema : R.Rule
identity-empty-schema = R.rule 0 0 (λ ()) (identity-images R.leaf R.leaf)

identity-extend-schema : R.Rule
identity-extend-schema = R.rule 4 2 (lookup (identity-images v1 v2 ∷ shift-images v2 v3 ∷ [])) (identity-images (R.node v0 v1) (R.node (Image.variable-code R.leaf) v3))

map-empty-schema : R.Rule
map-empty-schema = R.rule 1 0 (λ ()) (map-images v0 R.leaf R.leaf)

map-cons-schema : R.Rule
map-cons-schema = R.rule 5 2 (lookup (E.replaced (E.tuple-env v0) v1 v3 ∷ map-images v0 v2 v4 ∷ [])) (map-images v0 (R.node v1 v2) (R.node v3 v4))

images-empty-schema : R.Rule
images-empty-schema = R.rule 0 0 (λ ()) (equal-images R.leaf R.leaf)

images-cons-schema : R.Rule
images-cons-schema = R.rule 4 2 (lookup (E.equal v0 v2 ∷ equal-images v1 v3 ∷ [])) (equal-images (R.node v0 v1) (R.node v2 v3))

type-reflection-schema : R.Rule
type-reflection-schema = R.rule 7 5 (lookup (formed v0 v1 v2 ∷ formed v0 v3 v4 ∷ expanded-type v2 v5 ∷ expanded-type v4 v6 ∷ E.equal v5 v6 ∷ [])) (type-equal v0 v1 v2 v3 v4)

term-reflection-schema : R.Rule
term-reflection-schema = R.rule 9 5 (lookup (has v0 v1 v2 v3 ∷ has v0 v4 v5 v6 ∷ expanded-term v1 v7 ∷ expanded-term v4 v8 ∷ E.equal v7 v8 ∷ [])) (term-equal v0 v1 v2 v3 v4 v5 v6)

sub-reflection-schema : R.Rule
sub-reflection-schema = R.rule 6 5 (lookup (substitution v0 v1 v2 ∷ substitution v0 v1 v3 ∷ expanded-sub v2 v4 ∷ expanded-sub v3 v5 ∷ equal-images v4 v5 ∷ [])) (sub-equal v0 v1 v2 v3)

context-base-equal-schema : R.Rule
context-base-equal-schema = R.rule 2 1 (lookup (Reference.context v0 v1 ∷ [])) (context-equal (base-context v0) (base-context v1))

context-extend-equal-schema : R.Rule
context-extend-equal-schema = R.rule 7 6 (lookup (context-equal v0 v1 ∷ formed v0 v2 v3 ∷ formed v1 v2 v4 ∷ expanded-type v3 v5 ∷ expanded-type v4 v6 ∷ E.equal v5 v6 ∷ [])) (context-equal (extend v0 v2 v3) (extend v1 v2 v4))

context-base-unfold-schema : R.Rule
context-base-unfold-schema = R.rule 3 1 (lookup (Old.form v0 v1 v2 ∷ [])) (context-equal (base-context (Old.context-extend v0 v1 v2)) (extend (base-context v0) v1 (base-type v2)))

context-symmetry-schema : R.Rule
context-symmetry-schema = R.rule 2 1 (lookup (context-equal v0 v1 ∷ [])) (context-equal v1 v0)

context-transitivity-schema : R.Rule
context-transitivity-schema = R.rule 3 2 (lookup (context-equal v0 v1 ∷ context-equal v1 v2 ∷ [])) (context-equal v0 v2)

new-schemas : Tuple R.Rule 34
new-schemas = context-base-schema ∷ context-extend-schema ∷ type-base-schema ∷ type-universe-schema ∷ type-product-schema ∷ type-decode-schema ∷ type-action-schema ∷ term-base-schema ∷ term-universe-schema ∷ term-newest-schema ∷ term-application-schema ∷ term-action-schema ∷ sub-base-schema ∷ sub-empty-schema ∷ sub-identity-schema ∷ sub-weakening-schema ∷ sub-pair-schema ∷ sub-compose-schema ∷ shift-empty-schema ∷ shift-cons-schema ∷ identity-empty-schema ∷ identity-extend-schema ∷ map-empty-schema ∷ map-cons-schema ∷ images-empty-schema ∷ images-cons-schema ∷ type-reflection-schema ∷ term-reflection-schema ∷ sub-reflection-schema ∷ context-base-equal-schema ∷ context-extend-equal-schema ∷ context-base-unfold-schema ∷ context-symmetry-schema ∷ context-transitivity-schema ∷ []
schemas : Tuple R.Rule 191
schemas = Extension.append Points.schemas new-schemas
rules : Fin 191 → R.Rule
rules = lookup schemas

context-base-index : Fin 191
context-base-index = Extension.right 157 fzero
run-context-base : Extension.Action rules context-base-schema
run-context-base = R.apply context-base-index

context-extend-index : Fin 191
context-extend-index = Extension.right 157 (fsuc fzero)
run-context-extend : Extension.Action rules context-extend-schema
run-context-extend = R.apply context-extend-index

type-base-index : Fin 191
type-base-index = Extension.right 157 (fsuc (fsuc fzero))
run-type-base : Extension.Action rules type-base-schema
run-type-base = R.apply type-base-index

type-universe-index : Fin 191
type-universe-index = Extension.right 157 (fsuc (fsuc (fsuc fzero)))
run-type-universe : Extension.Action rules type-universe-schema
run-type-universe = R.apply type-universe-index

type-product-index : Fin 191
type-product-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc fzero))))
run-type-product : Extension.Action rules type-product-schema
run-type-product = R.apply type-product-index

type-decode-index : Fin 191
type-decode-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
run-type-decode : Extension.Action rules type-decode-schema
run-type-decode = R.apply type-decode-index

type-action-index : Fin 191
type-action-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
run-type-action : Extension.Action rules type-action-schema
run-type-action = R.apply type-action-index

term-base-index : Fin 191
term-base-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
run-term-base : Extension.Action rules term-base-schema
run-term-base = R.apply term-base-index

term-universe-index : Fin 191
term-universe-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
run-term-universe : Extension.Action rules term-universe-schema
run-term-universe = R.apply term-universe-index

term-newest-index : Fin 191
term-newest-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
run-term-newest : Extension.Action rules term-newest-schema
run-term-newest = R.apply term-newest-index

term-application-index : Fin 191
term-application-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
run-term-application : Extension.Action rules term-application-schema
run-term-application = R.apply term-application-index

term-action-index : Fin 191
term-action-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
run-term-action : Extension.Action rules term-action-schema
run-term-action = R.apply term-action-index

sub-base-index : Fin 191
sub-base-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
run-sub-base : Extension.Action rules sub-base-schema
run-sub-base = R.apply sub-base-index

sub-empty-index : Fin 191
sub-empty-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
run-sub-empty : Extension.Action rules sub-empty-schema
run-sub-empty = R.apply sub-empty-index

sub-identity-index : Fin 191
sub-identity-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
run-sub-identity : Extension.Action rules sub-identity-schema
run-sub-identity = R.apply sub-identity-index

sub-weakening-index : Fin 191
sub-weakening-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
run-sub-weakening : Extension.Action rules sub-weakening-schema
run-sub-weakening = R.apply sub-weakening-index

sub-pair-index : Fin 191
sub-pair-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
run-sub-pair : Extension.Action rules sub-pair-schema
run-sub-pair = R.apply sub-pair-index

sub-compose-index : Fin 191
sub-compose-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
run-sub-compose : Extension.Action rules sub-compose-schema
run-sub-compose = R.apply sub-compose-index

shift-empty-index : Fin 191
shift-empty-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
run-shift-empty : Extension.Action rules shift-empty-schema
run-shift-empty = R.apply shift-empty-index

shift-cons-index : Fin 191
shift-cons-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
run-shift-cons : Extension.Action rules shift-cons-schema
run-shift-cons = R.apply shift-cons-index

identity-empty-index : Fin 191
identity-empty-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
run-identity-empty : Extension.Action rules identity-empty-schema
run-identity-empty = R.apply identity-empty-index

identity-extend-index : Fin 191
identity-extend-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
run-identity-extend : Extension.Action rules identity-extend-schema
run-identity-extend = R.apply identity-extend-index

map-empty-index : Fin 191
map-empty-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))
run-map-empty : Extension.Action rules map-empty-schema
run-map-empty = R.apply map-empty-index

map-cons-index : Fin 191
map-cons-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))
run-map-cons : Extension.Action rules map-cons-schema
run-map-cons = R.apply map-cons-index

images-empty-index : Fin 191
images-empty-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))
run-images-empty : Extension.Action rules images-empty-schema
run-images-empty = R.apply images-empty-index

images-cons-index : Fin 191
images-cons-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))
run-images-cons : Extension.Action rules images-cons-schema
run-images-cons = R.apply images-cons-index

type-reflection-index : Fin 191
type-reflection-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))
run-type-reflection : Extension.Action rules type-reflection-schema
run-type-reflection = R.apply type-reflection-index

term-reflection-index : Fin 191
term-reflection-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))
run-term-reflection : Extension.Action rules term-reflection-schema
run-term-reflection = R.apply term-reflection-index

sub-reflection-index : Fin 191
sub-reflection-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))
run-sub-reflection : Extension.Action rules sub-reflection-schema
run-sub-reflection = R.apply sub-reflection-index

context-base-equal-index : Fin 191
context-base-equal-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))
run-context-base-equal : Extension.Action rules context-base-equal-schema
run-context-base-equal = R.apply context-base-equal-index

context-extend-equal-index : Fin 191
context-extend-equal-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))
run-context-extend-equal : Extension.Action rules context-extend-equal-schema
run-context-extend-equal = R.apply context-extend-equal-index

context-base-unfold-index : Fin 191
context-base-unfold-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))
run-context-base-unfold : Extension.Action rules context-base-unfold-schema
run-context-base-unfold = R.apply context-base-unfold-index

context-symmetry-index : Fin 191
context-symmetry-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))
run-context-symmetry : Extension.Action rules context-symmetry-schema
run-context-symmetry = R.apply context-symmetry-index

context-transitivity-index : Fin 191
context-transitivity-index = Extension.right 157 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))
run-context-transitivity : Extension.Action rules context-transitivity-schema
run-context-transitivity = R.apply context-transitivity-index

