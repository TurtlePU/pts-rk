{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedLawRules where

-- Explicit natural-model equations over delayed operation DATA. Each row is
-- an independent finite schema; scoped semantic admissibility is a separate
-- obligation, never a native typing premise. No term eta/lambda rule occurs.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import ChurchRuleNotation
open import CombinatoryDelayedPatterns
import CombinatoryDelayedRepresentationRules as Representation
import CombinatoryIntrinsicEqualityRules as Reference
import CombinatoryHeadRules as Heads
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup)
private variable n : Nat

lift-sub : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
lift-sub g d a A s = pair a A (compose g (weakening g a (type-action d A s)) s) newest

-- Fields: G.
context-reflexivity-schema : R.Rule
context-reflexivity-schema = R.rule 1 1 (lookup ((valid-context v0) ∷ [])) (context-equal v0 v0)

-- Fields: G a A.
type-reflexivity-schema : R.Rule
type-reflexivity-schema = R.rule 3 1 (lookup ((formed v0 v1 v2) ∷ [])) (type-equal v0 v1 v2 v1 v2)

-- Fields: G a A b B.
type-symmetry-schema : R.Rule
type-symmetry-schema = R.rule 5 1 (lookup ((type-equal v0 v1 v2 v3 v4) ∷ [])) (type-equal v0 v3 v4 v1 v2)

-- Fields: G a A b B c C.
type-transitivity-schema : R.Rule
type-transitivity-schema = R.rule 7 2 (lookup ((type-equal v0 v1 v2 v3 v4) ∷ (type-equal v0 v3 v4 v5 v6) ∷ [])) (type-equal v0 v1 v2 v5 v6)

-- Fields: G t a A.
term-reflexivity-schema : R.Rule
term-reflexivity-schema = R.rule 4 1 (lookup ((has v0 v1 v2 v3) ∷ [])) (term-equal v0 v1 v2 v3 v1 v2 v3)

-- Fields: G t a A u b B.
term-symmetry-schema : R.Rule
term-symmetry-schema = R.rule 7 1 (lookup ((term-equal v0 v1 v2 v3 v4 v5 v6) ∷ [])) (term-equal v0 v4 v5 v6 v1 v2 v3)

-- Fields: G t a A u b B v c C.
term-transitivity-schema : R.Rule
term-transitivity-schema = R.rule 10 2 (lookup ((term-equal v0 v1 v2 v3 v4 v5 v6) ∷ (term-equal v0 v4 v5 v6 v7 v8 v9) ∷ [])) (term-equal v0 v1 v2 v3 v7 v8 v9)

-- Fields: G D s.
sub-reflexivity-schema : R.Rule
sub-reflexivity-schema = R.rule 3 1 (lookup ((substitution v0 v1 v2) ∷ [])) (sub-equal v0 v1 v2 v2)

-- Fields: G D s t.
sub-symmetry-schema : R.Rule
sub-symmetry-schema = R.rule 4 1 (lookup ((sub-equal v0 v1 v2 v3) ∷ [])) (sub-equal v0 v1 v3 v2)

-- Fields: G D s t u.
sub-transitivity-schema : R.Rule
sub-transitivity-schema = R.rule 5 2 (lookup ((sub-equal v0 v1 v2 v3) ∷ (sub-equal v0 v1 v3 v4) ∷ [])) (sub-equal v0 v1 v2 v4)

-- Fields: G D s.
identity-left-schema : R.Rule
identity-left-schema = R.rule 3 1 (lookup ((substitution v0 v1 v2) ∷ [])) (sub-equal v0 v1 (compose v1 v2 (identity-sub v1)) v2)

-- Fields: G D s.
identity-right-schema : R.Rule
identity-right-schema = R.rule 3 1 (lookup ((substitution v0 v1 v2) ∷ [])) (sub-equal v0 v1 (compose v0 (identity-sub v0) v2) v2)

-- Fields: G D H X s t u.
associativity-schema : R.Rule
associativity-schema = R.rule 7 3 (lookup ((substitution v0 v1 v4) ∷ (substitution v1 v2 v5) ∷ (substitution v2 v3 v6) ∷ [])) (sub-equal v0 v3 (compose v2 (compose v1 v4 v5) v6) (compose v1 v4 (compose v2 v5 v6)))

-- Fields: G s.
empty-uniqueness-schema : R.Rule
empty-uniqueness-schema = R.rule 2 1 (lookup ((substitution v0 (base-context R.leaf) v1) ∷ [])) (sub-equal v0 (base-context R.leaf) v1 (empty-sub v0))

-- Fields: G a A.
type-identity-schema : R.Rule
type-identity-schema = R.rule 3 1 (lookup ((formed v0 v1 v2) ∷ [])) (type-equal v0 v1 (type-action v0 v2 (identity-sub v0)) v1 v2)

-- Fields: G D H a A s t.
type-composition-schema : R.Rule
type-composition-schema = R.rule 7 3 (lookup ((formed v2 v3 v4) ∷ (substitution v0 v1 v5) ∷ (substitution v1 v2 v6) ∷ [])) (type-equal v0 v3 (type-action v1 (type-action v2 v4 v6) v5) v3 (type-action v2 v4 (compose v1 v5 v6)))

-- Fields: G t a A.
term-identity-schema : R.Rule
term-identity-schema = R.rule 4 1 (lookup ((has v0 v1 v2 v3) ∷ [])) (term-equal v0 (term-action v0 v1 (identity-sub v0)) v2 (type-action v0 v3 (identity-sub v0)) v1 v2 v3)

-- Fields: G D H t a A s u.
term-composition-schema : R.Rule
term-composition-schema = R.rule 8 3 (lookup ((has v2 v3 v4 v5) ∷ (substitution v0 v1 v6) ∷ (substitution v1 v2 v7) ∷ [])) (term-equal v0 (term-action v1 (term-action v2 v3 v7) v6) v4 (type-action v1 (type-action v2 v5 v7) v6) (term-action v2 v3 (compose v1 v6 v7)) v4 (type-action v2 v5 (compose v1 v6 v7)))

-- Fields: G D i s.
universe-action-schema : R.Rule
universe-action-schema = R.rule 4 1 (lookup ((substitution v0 v1 v3) ∷ [])) (type-equal v0 R.leaf (type-action v1 (universe-type v2) v3) R.leaf (universe-type v2))

-- Fields: G D i s.
universe-term-action-schema : R.Rule
universe-term-action-schema = R.rule 4 1 (lookup ((substitution v0 v1 v3) ∷ [])) (term-equal v0 (term-action v1 (universe-term v2) v3) R.leaf (type-action v1 (universe-type R.leaf) v3) (universe-term v2) R.leaf (universe-type R.leaf))

-- Fields: G i.
decode-universe-schema : R.Rule
decode-universe-schema = R.rule 2 1 (lookup ((valid-context v0) ∷ [])) (type-equal v0 R.leaf (decode R.leaf (universe-term v1)) R.leaf (universe-type v1))

-- Fields: G D a t s.
decode-action-schema : R.Rule
decode-action-schema = R.rule 5 2 (lookup ((has v1 v3 R.leaf (universe-type v2)) ∷ (substitution v0 v1 v4) ∷ [])) (type-equal v0 v2 (type-action v1 (decode v2 v3) v4) v2 (decode v2 (term-action v1 v3 v4)))

-- Fields: G D a b A B s p.
product-action-schema : R.Rule
product-action-schema = R.rule 8 4 (lookup ((formed v1 v2 v4) ∷ (formed (extend v1 v2 v4) v3 v5) ∷ (Heads.maximum (R.node R.leaf v2) v3 v7) ∷ (substitution v0 v1 v6) ∷ [])) (type-equal v0 v7 (type-action v1 (product v2 v3 v4 v5) v6) v7 (product v2 v3 (type-action v1 v4 v6) (type-action (extend v1 v2 v4) v5 (lift-sub v0 v1 v2 v4 v6))))

-- Fields: G D a b A B f x s p.
application-action-schema : R.Rule
application-action-schema = R.rule 10 6 (lookup ((formed v1 v2 v4) ∷ (formed (extend v1 v2 v4) v3 v5) ∷ (Heads.maximum (R.node R.leaf v2) v3 v9) ∷ (has v1 v6 v9 (product v2 v3 v4 v5)) ∷ (has v1 v7 v2 v4) ∷ (substitution v0 v1 v8) ∷ [])) (term-equal v0 (term-action v1 (application v2 v3 v4 v5 v6 v7) v8) v3 (type-action v1 (type-action (extend v1 v2 v4) v5 (singleton v1 v2 v4 v7)) v8) (application v2 v3 (type-action v1 v4 v8) (type-action (extend v1 v2 v4) v5 (lift-sub v0 v1 v2 v4 v8)) (term-action v1 v6 v8) (term-action v1 v7 v8)) v3 (type-action (extend v0 v2 (type-action v1 v4 v8)) (type-action (extend v1 v2 v4) v5 (lift-sub v0 v1 v2 v4 v8)) (singleton v0 v2 (type-action v1 v4 v8) (term-action v1 v7 v8))))

-- Fields: G D a A s t.
weakening-pair-schema : R.Rule
weakening-pair-schema = R.rule 6 3 (lookup ((substitution v0 v1 v4) ∷ (formed v1 v2 v3) ∷ (has v0 v5 v2 (type-action v1 v3 v4)) ∷ [])) (sub-equal v0 v1 (compose (extend v1 v2 v3) (pair v2 v3 v4 v5) (weakening v1 v2 v3)) v4)

-- Fields: G D a A s t.
newest-pair-schema : R.Rule
newest-pair-schema = R.rule 6 3 (lookup ((substitution v0 v1 v4) ∷ (formed v1 v2 v3) ∷ (has v0 v5 v2 (type-action v1 v3 v4)) ∷ [])) (term-equal v0 (term-action (extend v1 v2 v3) newest (pair v2 v3 v4 v5)) v2 (type-action (extend v1 v2 v3) (type-action v1 v3 (weakening v1 v2 v3)) (pair v2 v3 v4 v5)) v5 v2 (type-action v1 v3 v4))

-- Fields: G D a A s.
pair-eta-schema : R.Rule
pair-eta-schema = R.rule 5 2 (lookup ((formed v1 v2 v3) ∷ (substitution v0 (extend v1 v2 v3) v4) ∷ [])) (sub-equal v0 (extend v1 v2 v3) (pair v2 v3 (compose (extend v1 v2 v3) v4 (weakening v1 v2 v3)) (term-action (extend v1 v2 v3) newest v4)) v4)

-- Fields: G D H a A s t u.
pair-composition-schema : R.Rule
pair-composition-schema = R.rule 8 4 (lookup ((formed v2 v3 v4) ∷ (substitution v1 v2 v5) ∷ (has v1 v6 v3 (type-action v2 v4 v5)) ∷ (substitution v0 v1 v7) ∷ [])) (sub-equal v0 (extend v2 v3 v4) (compose v1 v7 (pair v3 v4 v5 v6)) (pair v3 v4 (compose v1 v7 v5) (term-action v1 v6 v7)))

-- Fields: G D a A B.
context-extension-congruence-schema : R.Rule
context-extension-congruence-schema = R.rule 5 3 (lookup ((context-equal v0 v1) ∷ (type-equal v0 v2 v3 v2 v4) ∷ (formed v1 v2 v4) ∷ [])) (context-equal (extend v0 v2 v3) (extend v1 v2 v4))

-- Fields: G a b A F B E p.
product-congruence-schema : R.Rule
product-congruence-schema = R.rule 8 4 (lookup ((type-equal v0 v1 v3 v1 v4) ∷ (type-equal (extend v0 v1 v3) v2 v5 v2 v6) ∷ (formed (extend v0 v1 v4) v2 v6) ∷ (Heads.maximum (R.node R.leaf v1) v2 v7) ∷ [])) (type-equal v0 v7 (product v1 v2 v3 v5) v7 (product v1 v2 v4 v6))

-- Fields: G a t u.
decode-congruence-schema : R.Rule
decode-congruence-schema = R.rule 4 1 (lookup ((term-equal v0 v2 R.leaf (universe-type v1) v3 R.leaf (universe-type v1)) ∷ [])) (type-equal v0 v1 (decode v1 v2) v1 (decode v1 v3))

-- Fields: G D a A b B s t.
type-action-congruence-schema : R.Rule
type-action-congruence-schema = R.rule 8 2 (lookup ((type-equal v1 v2 v3 v4 v5) ∷ (sub-equal v0 v1 v6 v7) ∷ [])) (type-equal v0 v2 (type-action v1 v3 v6) v4 (type-action v1 v5 v7))

-- Fields: G D t a A u b B s v.
term-action-congruence-schema : R.Rule
term-action-congruence-schema = R.rule 10 2 (lookup ((term-equal v1 v2 v3 v4 v5 v6 v7) ∷ (sub-equal v0 v1 v8 v9) ∷ [])) (term-equal v0 (term-action v1 v2 v8) v3 (type-action v1 v4 v8) (term-action v1 v5 v9) v6 (type-action v1 v7 v9))

-- Fields: G a b A F B E f h x y p.
application-congruence-schema : R.Rule
application-congruence-schema = R.rule 12 6 (lookup ((type-equal v0 v1 v3 v1 v4) ∷ (type-equal (extend v0 v1 v3) v2 v5 v2 v6) ∷ (formed (extend v0 v1 v4) v2 v6) ∷ (Heads.maximum (R.node R.leaf v1) v2 v11) ∷ (term-equal v0 v7 v11 (product v1 v2 v3 v5) v8 v11 (product v1 v2 v4 v6)) ∷ (term-equal v0 v9 v1 v3 v10 v1 v4) ∷ [])) (term-equal v0 (application v1 v2 v3 v5 v7 v9) v2 (type-action (extend v0 v1 v3) v5 (singleton v0 v1 v3 v9)) (application v1 v2 v4 v6 v8 v10) v2 (type-action (extend v0 v1 v4) v6 (singleton v0 v1 v4 v10)))

-- Fields: G D H s t u v.
composition-congruence-schema : R.Rule
composition-congruence-schema = R.rule 7 2 (lookup ((sub-equal v0 v1 v3 v4) ∷ (sub-equal v1 v2 v5 v6) ∷ [])) (sub-equal v0 v2 (compose v1 v3 v5) (compose v1 v4 v6))

-- Fields: G D a A B s t x y.
pair-congruence-schema : R.Rule
pair-congruence-schema = R.rule 9 3 (lookup ((type-equal v1 v2 v3 v2 v4) ∷ (sub-equal v0 v1 v5 v6) ∷ (term-equal v0 v7 v2 (type-action v1 v3 v5) v8 v2 (type-action v1 v4 v6)) ∷ [])) (sub-equal v0 (extend v1 v2 v3) (pair v2 v3 v5 v7) (pair v2 v4 v6 v8))

-- Fields: G a A B.
weakening-congruence-schema : R.Rule
weakening-congruence-schema = R.rule 4 1 (lookup ((type-equal v0 v1 v2 v1 v3) ∷ [])) (sub-equal (extend v0 v1 v2) v0 (weakening v0 v1 v2) (weakening v0 v1 v3))

-- Fields: G D.
identity-context-congruence-schema : R.Rule
identity-context-congruence-schema = R.rule 2 1 (lookup ((context-equal v0 v1) ∷ [])) (sub-equal v0 v0 (identity-sub v0) (identity-sub v1))

-- Fields: G D.
empty-context-congruence-schema : R.Rule
empty-context-congruence-schema = R.rule 2 1 (lookup ((context-equal v0 v1) ∷ [])) (sub-equal v0 (base-context R.leaf) (empty-sub v0) (empty-sub v1))

-- Fields: G D a A b B.
type-equality-context-schema : R.Rule
type-equality-context-schema = R.rule 6 2 (lookup ((context-equal v0 v1) ∷ (type-equal v0 v2 v3 v4 v5) ∷ [])) (type-equal v1 v2 v3 v4 v5)

-- Fields: G D t a A u b B.
term-equality-context-schema : R.Rule
term-equality-context-schema = R.rule 8 2 (lookup ((context-equal v0 v1) ∷ (term-equal v0 v2 v3 v4 v5 v6 v7) ∷ [])) (term-equal v1 v2 v3 v4 v5 v6 v7)

-- Fields: G D H X s t.
sub-equality-context-schema : R.Rule
sub-equality-context-schema = R.rule 6 3 (lookup ((context-equal v0 v1) ∷ (context-equal v2 v3) ∷ (sub-equal v0 v2 v4 v5) ∷ [])) (sub-equal v1 v3 v4 v5)

-- Fields: G a A b B.
base-type-equality-schema : R.Rule
base-type-equality-schema = R.rule 5 1 (lookup ((Reference.type v0 v1 v2 v3 v4) ∷ [])) (type-equal (base-context v0) v1 (base-type v2) v3 (base-type v4))

-- Fields: G t a A u b B.
base-term-equality-schema : R.Rule
base-term-equality-schema = R.rule 7 1 (lookup ((Reference.term v0 v1 v2 v3 v4 v5 v6) ∷ [])) (term-equal (base-context v0) (base-term v1) v2 (base-type v3) (base-term v4) v5 (base-type v6))

-- Fields: G D s t.
base-sub-equality-schema : R.Rule
base-sub-equality-schema = R.rule 4 1 (lookup ((Reference.substitution v0 v1 v2 v3) ∷ [])) (sub-equal (base-context v0) (base-context v1) (base-sub v2) (base-sub v3))

law-count : Nat
law-count = 45

new-schemas : Tuple R.Rule law-count
new-schemas = context-reflexivity-schema ∷ type-reflexivity-schema ∷ type-symmetry-schema ∷ type-transitivity-schema ∷ term-reflexivity-schema ∷ term-symmetry-schema ∷ term-transitivity-schema ∷ sub-reflexivity-schema ∷ sub-symmetry-schema ∷ sub-transitivity-schema ∷ identity-left-schema ∷ identity-right-schema ∷ associativity-schema ∷ empty-uniqueness-schema ∷ type-identity-schema ∷ type-composition-schema ∷ term-identity-schema ∷ term-composition-schema ∷ universe-action-schema ∷ universe-term-action-schema ∷ decode-universe-schema ∷ decode-action-schema ∷ product-action-schema ∷ application-action-schema ∷ weakening-pair-schema ∷ newest-pair-schema ∷ pair-eta-schema ∷ pair-composition-schema ∷ context-extension-congruence-schema ∷ product-congruence-schema ∷ decode-congruence-schema ∷ type-action-congruence-schema ∷ term-action-congruence-schema ∷ application-congruence-schema ∷ composition-congruence-schema ∷ pair-congruence-schema ∷ weakening-congruence-schema ∷ identity-context-congruence-schema ∷ empty-context-congruence-schema ∷ type-equality-context-schema ∷ term-equality-context-schema ∷ sub-equality-context-schema ∷ base-type-equality-schema ∷ base-term-equality-schema ∷ base-sub-equality-schema ∷ []

schemas : Tuple R.Rule 236
schemas = Extension.append Representation.schemas new-schemas
rules : Fin 236 → R.Rule
rules = lookup schemas

context-reflexivity-index : Fin 236
context-reflexivity-index = Extension.right 191 fzero
run-context-reflexivity : Extension.Action rules context-reflexivity-schema
run-context-reflexivity = R.apply context-reflexivity-index

type-reflexivity-index : Fin 236
type-reflexivity-index = Extension.right 191 (fsuc fzero)
run-type-reflexivity : Extension.Action rules type-reflexivity-schema
run-type-reflexivity = R.apply type-reflexivity-index

type-symmetry-index : Fin 236
type-symmetry-index = Extension.right 191 (fsuc (fsuc fzero))
run-type-symmetry : Extension.Action rules type-symmetry-schema
run-type-symmetry = R.apply type-symmetry-index

type-transitivity-index : Fin 236
type-transitivity-index = Extension.right 191 (fsuc (fsuc (fsuc fzero)))
run-type-transitivity : Extension.Action rules type-transitivity-schema
run-type-transitivity = R.apply type-transitivity-index

term-reflexivity-index : Fin 236
term-reflexivity-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc fzero))))
run-term-reflexivity : Extension.Action rules term-reflexivity-schema
run-term-reflexivity = R.apply term-reflexivity-index

term-symmetry-index : Fin 236
term-symmetry-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
run-term-symmetry : Extension.Action rules term-symmetry-schema
run-term-symmetry = R.apply term-symmetry-index

term-transitivity-index : Fin 236
term-transitivity-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
run-term-transitivity : Extension.Action rules term-transitivity-schema
run-term-transitivity = R.apply term-transitivity-index

sub-reflexivity-index : Fin 236
sub-reflexivity-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
run-sub-reflexivity : Extension.Action rules sub-reflexivity-schema
run-sub-reflexivity = R.apply sub-reflexivity-index

sub-symmetry-index : Fin 236
sub-symmetry-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
run-sub-symmetry : Extension.Action rules sub-symmetry-schema
run-sub-symmetry = R.apply sub-symmetry-index

sub-transitivity-index : Fin 236
sub-transitivity-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
run-sub-transitivity : Extension.Action rules sub-transitivity-schema
run-sub-transitivity = R.apply sub-transitivity-index

identity-left-index : Fin 236
identity-left-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
run-identity-left : Extension.Action rules identity-left-schema
run-identity-left = R.apply identity-left-index

identity-right-index : Fin 236
identity-right-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
run-identity-right : Extension.Action rules identity-right-schema
run-identity-right = R.apply identity-right-index

associativity-index : Fin 236
associativity-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
run-associativity : Extension.Action rules associativity-schema
run-associativity = R.apply associativity-index

empty-uniqueness-index : Fin 236
empty-uniqueness-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
run-empty-uniqueness : Extension.Action rules empty-uniqueness-schema
run-empty-uniqueness = R.apply empty-uniqueness-index

type-identity-index : Fin 236
type-identity-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
run-type-identity : Extension.Action rules type-identity-schema
run-type-identity = R.apply type-identity-index

type-composition-index : Fin 236
type-composition-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
run-type-composition : Extension.Action rules type-composition-schema
run-type-composition = R.apply type-composition-index

term-identity-index : Fin 236
term-identity-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
run-term-identity : Extension.Action rules term-identity-schema
run-term-identity = R.apply term-identity-index

term-composition-index : Fin 236
term-composition-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
run-term-composition : Extension.Action rules term-composition-schema
run-term-composition = R.apply term-composition-index

universe-action-index : Fin 236
universe-action-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
run-universe-action : Extension.Action rules universe-action-schema
run-universe-action = R.apply universe-action-index

universe-term-action-index : Fin 236
universe-term-action-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
run-universe-term-action : Extension.Action rules universe-term-action-schema
run-universe-term-action = R.apply universe-term-action-index

decode-universe-index : Fin 236
decode-universe-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
run-decode-universe : Extension.Action rules decode-universe-schema
run-decode-universe = R.apply decode-universe-index

decode-action-index : Fin 236
decode-action-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
run-decode-action : Extension.Action rules decode-action-schema
run-decode-action = R.apply decode-action-index

product-action-index : Fin 236
product-action-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))
run-product-action : Extension.Action rules product-action-schema
run-product-action = R.apply product-action-index

application-action-index : Fin 236
application-action-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))
run-application-action : Extension.Action rules application-action-schema
run-application-action = R.apply application-action-index

weakening-pair-index : Fin 236
weakening-pair-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))
run-weakening-pair : Extension.Action rules weakening-pair-schema
run-weakening-pair = R.apply weakening-pair-index

newest-pair-index : Fin 236
newest-pair-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))
run-newest-pair : Extension.Action rules newest-pair-schema
run-newest-pair = R.apply newest-pair-index

pair-eta-index : Fin 236
pair-eta-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))
run-pair-eta : Extension.Action rules pair-eta-schema
run-pair-eta = R.apply pair-eta-index

pair-composition-index : Fin 236
pair-composition-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))
run-pair-composition : Extension.Action rules pair-composition-schema
run-pair-composition = R.apply pair-composition-index

context-extension-congruence-index : Fin 236
context-extension-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))
run-context-extension-congruence : Extension.Action rules context-extension-congruence-schema
run-context-extension-congruence = R.apply context-extension-congruence-index

product-congruence-index : Fin 236
product-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))
run-product-congruence : Extension.Action rules product-congruence-schema
run-product-congruence = R.apply product-congruence-index

decode-congruence-index : Fin 236
decode-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))
run-decode-congruence : Extension.Action rules decode-congruence-schema
run-decode-congruence = R.apply decode-congruence-index

type-action-congruence-index : Fin 236
type-action-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))
run-type-action-congruence : Extension.Action rules type-action-congruence-schema
run-type-action-congruence = R.apply type-action-congruence-index

term-action-congruence-index : Fin 236
term-action-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))
run-term-action-congruence : Extension.Action rules term-action-congruence-schema
run-term-action-congruence = R.apply term-action-congruence-index

application-congruence-index : Fin 236
application-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))
run-application-congruence : Extension.Action rules application-congruence-schema
run-application-congruence = R.apply application-congruence-index

composition-congruence-index : Fin 236
composition-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))
run-composition-congruence : Extension.Action rules composition-congruence-schema
run-composition-congruence = R.apply composition-congruence-index

pair-congruence-index : Fin 236
pair-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))
run-pair-congruence : Extension.Action rules pair-congruence-schema
run-pair-congruence = R.apply pair-congruence-index

weakening-congruence-index : Fin 236
weakening-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))
run-weakening-congruence : Extension.Action rules weakening-congruence-schema
run-weakening-congruence = R.apply weakening-congruence-index

identity-context-congruence-index : Fin 236
identity-context-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))
run-identity-context-congruence : Extension.Action rules identity-context-congruence-schema
run-identity-context-congruence = R.apply identity-context-congruence-index

empty-context-congruence-index : Fin 236
empty-context-congruence-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))
run-empty-context-congruence : Extension.Action rules empty-context-congruence-schema
run-empty-context-congruence = R.apply empty-context-congruence-index

type-equality-context-index : Fin 236
type-equality-context-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))
run-type-equality-context : Extension.Action rules type-equality-context-schema
run-type-equality-context = R.apply type-equality-context-index

term-equality-context-index : Fin 236
term-equality-context-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))
run-term-equality-context : Extension.Action rules term-equality-context-schema
run-term-equality-context = R.apply term-equality-context-index

sub-equality-context-index : Fin 236
sub-equality-context-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))
run-sub-equality-context : Extension.Action rules sub-equality-context-schema
run-sub-equality-context = R.apply sub-equality-context-index

base-type-equality-index : Fin 236
base-type-equality-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))
run-base-type-equality : Extension.Action rules base-type-equality-schema
run-base-type-equality = R.apply base-type-equality-index

base-term-equality-index : Fin 236
base-term-equality-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))
run-base-term-equality : Extension.Action rules base-term-equality-schema
run-base-term-equality = R.apply base-term-equality-index

base-sub-equality-index : Fin 236
base-sub-equality-index = Extension.right 191 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))
run-base-sub-equality : Extension.Action rules base-sub-equality-schema
run-base-sub-equality = R.apply base-sub-equality-index

