{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedPointRules where

-- Source-mirroring delayed point operations. The independent135 backend is
-- an unchanged prefix. Every computational operation result is a literal
-- finite constructor, so native recoding is homomorphic on arbitrary fields.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import ChurchRuleNotation
open import CombinatoryDelayedPatterns
import CombinatoryIntrinsicRules as Old
import CombinatoryIntrinsicEqualityRules as Reference
import CombinatoryHeadRules as Heads
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup)

context-base-schema : R.Rule
context-base-schema = R.rule 1 1 (lookup (Old.good v0 ∷ [])) (valid-context (base-context v0))

context-extend-schema : R.Rule
context-extend-schema = R.rule 3 2 (lookup (valid-context v0 ∷ formed v0 v1 v2 ∷ [])) (valid-context (extend v0 v1 v2))

type-base-schema : R.Rule
type-base-schema = R.rule 3 1 (lookup (Old.form v0 v1 v2 ∷ [])) (formed (base-context v0) v1 (base-type v2))

term-base-schema : R.Rule
term-base-schema = R.rule 4 1 (lookup (Old.has v0 v1 v2 v3 ∷ [])) (has (base-context v0) (base-term v1) v2 (base-type v3))

sub-base-schema : R.Rule
sub-base-schema = R.rule 3 1 (lookup (Old.sub v0 v1 v2 ∷ [])) (substitution (base-context v0) (base-context v1) (base-sub v2))

type-universe-schema : R.Rule
type-universe-schema = R.rule 2 1 (lookup (valid-context v0 ∷ [])) (formed v0 R.leaf (universe-type v1))

type-product-schema : R.Rule
type-product-schema = R.rule 6 3 (lookup (formed v0 v1 v3 ∷ formed (extend v0 v1 v3) v2 v4 ∷ Heads.maximum (R.node R.leaf v1) v2 v5 ∷ [])) (formed v0 v5 (product v1 v2 v3 v4))

type-decode-schema : R.Rule
type-decode-schema = R.rule 3 1 (lookup (has v0 v2 R.leaf (universe-type v1) ∷ [])) (formed v0 v1 (decode v1 v2))

type-action-schema : R.Rule
type-action-schema = R.rule 5 2 (lookup (formed v1 v2 v3 ∷ substitution v0 v1 v4 ∷ [])) (formed v0 v2 (type-action v1 v3 v4))

term-universe-schema : R.Rule
term-universe-schema = R.rule 2 1 (lookup (valid-context v0 ∷ [])) (has v0 (universe-term v1) R.leaf (universe-type R.leaf))

term-newest-schema : R.Rule
term-newest-schema = R.rule 3 1 (lookup (formed v0 v1 v2 ∷ [])) (has (extend v0 v1 v2) newest v1 (type-action v0 v2 (weakening v0 v1 v2)))

term-application-schema : R.Rule
term-application-schema = R.rule 8 5 (lookup (formed v0 v1 v3 ∷ formed (extend v0 v1 v3) v2 v4 ∷ Heads.maximum (R.node R.leaf v1) v2 v7 ∷ has v0 v5 v7 (product v1 v2 v3 v4) ∷ has v0 v6 v1 v3 ∷ [])) (has v0 (application v1 v2 v3 v4 v5 v6) v2 (type-action (extend v0 v1 v3) v4 (singleton v0 v1 v3 v6)))

term-action-schema : R.Rule
term-action-schema = R.rule 6 2 (lookup (has v1 v2 v3 v4 ∷ substitution v0 v1 v5 ∷ [])) (has v0 (term-action v1 v2 v5) v3 (type-action v1 v4 v5))

sub-empty-schema : R.Rule
sub-empty-schema = R.rule 1 1 (lookup (valid-context v0 ∷ [])) (substitution v0 (base-context R.leaf) (empty-sub v0))

sub-identity-schema : R.Rule
sub-identity-schema = R.rule 1 1 (lookup (valid-context v0 ∷ [])) (substitution v0 v0 (identity-sub v0))

sub-weakening-schema : R.Rule
sub-weakening-schema = R.rule 3 1 (lookup (formed v0 v1 v2 ∷ [])) (substitution (extend v0 v1 v2) v0 (weakening v0 v1 v2))

sub-pair-schema : R.Rule
sub-pair-schema = R.rule 6 3 (lookup (substitution v0 v1 v4 ∷ formed v1 v2 v3 ∷ has v0 v5 v2 (type-action v1 v3 v4) ∷ [])) (substitution v0 (extend v1 v2 v3) (pair v2 v3 v4 v5))

sub-compose-schema : R.Rule
sub-compose-schema = R.rule 5 2 (lookup (substitution v0 v1 v3 ∷ substitution v1 v2 v4 ∷ [])) (substitution v0 v2 (compose v1 v3 v4))

term-convert-schema : R.Rule
term-convert-schema = R.rule 6 2 (lookup (has v0 v1 v2 v3 ∷ type-equal v0 v2 v3 v4 v5 ∷ [])) (has v0 v1 v4 v5)

type-context-schema : R.Rule
type-context-schema = R.rule 4 2 (lookup (context-equal v0 v1 ∷ formed v0 v2 v3 ∷ [])) (formed v1 v2 v3)

term-context-schema : R.Rule
term-context-schema = R.rule 5 2 (lookup (context-equal v0 v1 ∷ has v0 v2 v3 v4 ∷ [])) (has v1 v2 v3 v4)

sub-context-schema : R.Rule
sub-context-schema = R.rule 5 3 (lookup (context-equal v0 v1 ∷ context-equal v2 v3 ∷ substitution v0 v2 v4 ∷ [])) (substitution v1 v3 v4)

new-schemas : Tuple R.Rule 22
new-schemas = context-base-schema ∷ context-extend-schema ∷ type-base-schema ∷ term-base-schema ∷ sub-base-schema ∷ type-universe-schema ∷ type-product-schema ∷ type-decode-schema ∷ type-action-schema ∷ term-universe-schema ∷ term-newest-schema ∷ term-application-schema ∷ term-action-schema ∷ sub-empty-schema ∷ sub-identity-schema ∷ sub-weakening-schema ∷ sub-pair-schema ∷ sub-compose-schema ∷ term-convert-schema ∷ type-context-schema ∷ term-context-schema ∷ sub-context-schema ∷ []
schemas : Tuple R.Rule 157
schemas = Extension.append Reference.schemas new-schemas
rules : Fin 157 → R.Rule
rules = lookup schemas

context-base-index : Fin 157
context-base-index = Extension.right 135 fzero
run-context-base : Extension.Action rules context-base-schema
run-context-base = R.apply context-base-index

context-extend-index : Fin 157
context-extend-index = Extension.right 135 (fsuc fzero)
run-context-extend : Extension.Action rules context-extend-schema
run-context-extend = R.apply context-extend-index

type-base-index : Fin 157
type-base-index = Extension.right 135 (fsuc (fsuc fzero))
run-type-base : Extension.Action rules type-base-schema
run-type-base = R.apply type-base-index

term-base-index : Fin 157
term-base-index = Extension.right 135 (fsuc (fsuc (fsuc fzero)))
run-term-base : Extension.Action rules term-base-schema
run-term-base = R.apply term-base-index

sub-base-index : Fin 157
sub-base-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc fzero))))
run-sub-base : Extension.Action rules sub-base-schema
run-sub-base = R.apply sub-base-index

type-universe-index : Fin 157
type-universe-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
run-type-universe : Extension.Action rules type-universe-schema
run-type-universe = R.apply type-universe-index

type-product-index : Fin 157
type-product-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
run-type-product : Extension.Action rules type-product-schema
run-type-product = R.apply type-product-index

type-decode-index : Fin 157
type-decode-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
run-type-decode : Extension.Action rules type-decode-schema
run-type-decode = R.apply type-decode-index

type-action-index : Fin 157
type-action-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
run-type-action : Extension.Action rules type-action-schema
run-type-action = R.apply type-action-index

term-universe-index : Fin 157
term-universe-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
run-term-universe : Extension.Action rules term-universe-schema
run-term-universe = R.apply term-universe-index

term-newest-index : Fin 157
term-newest-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
run-term-newest : Extension.Action rules term-newest-schema
run-term-newest = R.apply term-newest-index

term-application-index : Fin 157
term-application-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
run-term-application : Extension.Action rules term-application-schema
run-term-application = R.apply term-application-index

term-action-index : Fin 157
term-action-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
run-term-action : Extension.Action rules term-action-schema
run-term-action = R.apply term-action-index

sub-empty-index : Fin 157
sub-empty-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
run-sub-empty : Extension.Action rules sub-empty-schema
run-sub-empty = R.apply sub-empty-index

sub-identity-index : Fin 157
sub-identity-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
run-sub-identity : Extension.Action rules sub-identity-schema
run-sub-identity = R.apply sub-identity-index

sub-weakening-index : Fin 157
sub-weakening-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
run-sub-weakening : Extension.Action rules sub-weakening-schema
run-sub-weakening = R.apply sub-weakening-index

sub-pair-index : Fin 157
sub-pair-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
run-sub-pair : Extension.Action rules sub-pair-schema
run-sub-pair = R.apply sub-pair-index

sub-compose-index : Fin 157
sub-compose-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
run-sub-compose : Extension.Action rules sub-compose-schema
run-sub-compose = R.apply sub-compose-index

term-convert-index : Fin 157
term-convert-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
run-term-convert : Extension.Action rules term-convert-schema
run-term-convert = R.apply term-convert-index

type-context-index : Fin 157
type-context-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
run-type-context : Extension.Action rules type-context-schema
run-type-context = R.apply type-context-index

term-context-index : Fin 157
term-context-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
run-term-context : Extension.Action rules term-context-schema
run-term-context = R.apply term-context-index

sub-context-index : Fin 157
sub-context-index = Extension.right 135 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
run-sub-context : Extension.Action rules sub-context-schema
run-sub-context = R.apply sub-context-index

