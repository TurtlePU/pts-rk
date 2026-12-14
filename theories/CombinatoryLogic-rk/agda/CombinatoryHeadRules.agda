{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHeadRules where

-- Finite fixed-head schemas, including explicit unary maximum certificates.
-- Each schema preserves the literal original declared telescope and body.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import ChurchRuleSyntax as R
import ChurchRuleExtension as E
open import ChurchRuleNotation
import CombinatoryDataTree as D
import CombinatoryEqualityRules as Equality
import CombinatoryHeadRulePatterns as H
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; fields1; fields2; fields3; tag; univ)
open import CombinatoryReadbackRules using (function; product)
private variable n : Nat

fields4 : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
fields4 a b c d = R.node a (fields3 b c d)
maximum : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
maximum a b r = tag 10 (fields3 a b r)
fixed term : R.Pattern n → R.Pattern n → R.Pattern n
fixed h ts = tag 11 (fields2 h ts)
term ts t = tag 12 (fields2 ts t)
cut : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
cut ts k d us = tag 13 (fields4 ts k d us)
domain exposed : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
domain ts j us = tag 14 (fields3 ts j us)
exposed ts e t = tag 15 (fields3 ts e t)

maximum-judgment : D.Tree → D.Tree → D.Tree → D.Tree
maximum-judgment a b r = D.tag 10 (D.field3 a b r)
fixed-judgment term-judgment : D.Tree → D.Tree → D.Tree
fixed-judgment h ts = D.tag 11 (D.field2 h ts)
term-judgment ts t = D.tag 12 (D.field2 ts t)
cut-judgment : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
cut-judgment ts k d us = D.tag 13 (D.field4 ts k d us)
domain-judgment exposed-judgment : D.Tree → D.Tree → D.Tree → D.Tree
domain-judgment ts j us = D.tag 14 (D.field3 ts j us)
exposed-judgment ts e t = D.tag 15 (D.field3 ts e t)

new-schemas : Tuple R.Rule 29
new-schemas =
  R.rule 1 0 (λ ()) (maximum R.leaf v0 v0) ∷
  R.rule 1 0 (λ ()) (maximum (H.successor v0) R.leaf (H.successor v0)) ∷
  R.rule 3 1 (lookup (maximum v0 v1 v2 ∷ [])) (maximum (H.successor v0) (H.successor v1) (H.successor v2)) ∷
  R.rule 2 0 (λ ()) (fixed (H.k v0 v1) (H.k-telescope v0 v1)) ∷
  R.rule 3 1 (lookup (maximum (H.successor v0) v1 v2 ∷ [])) (fixed (H.p v0 v1) (H.p-telescope v0 v1 v2)) ∷
  R.rule 3 0 (λ ()) (fixed (H.s v0 v1 v2) (H.s-telescope v0 v1 v2)) ∷
  R.rule 1 0 (λ ()) (fixed (H.identity-head v0) (H.bind (univ v0) (H.bind (H.bound 0) (H.end (H.bound 1))))) ∷
  R.rule 2 0 (λ ()) (fixed (H.i6 v0 v1) (H.bind (univ v0) (H.end (univ (H.successor v0))))) ∷
  R.rule 2 0 (λ ()) (fixed (H.i7 v0 v1) (H.bind (univ v0) (H.bind (H.bound 0) (H.end (univ R.leaf))))) ∷
  R.rule 3 0 (λ ()) (fixed (H.p3 v0 v1 v2) (H.bind (univ v0) (H.end (univ (H.successor (H.successor v0)))))) ∷
  R.rule 1 0 (λ ()) (term (H.end v0) v0) ∷
  R.rule 3 1 (lookup (term v1 v2 ∷ [])) (term (H.bind v0 v1) (product v0 v2)) ∷
  R.rule 2 0 (λ ()) (cut v0 R.leaf v1 (H.end (univ v1))) ∷
  R.rule 5 1 (lookup (cut v1 v2 v3 v4 ∷ [])) (cut (H.bind v0 v1) (H.successor v2) v3 (H.bind v0 v4)) ∷
  R.rule 2 0 (λ ()) (domain (H.bind v0 v1) R.leaf (H.end v0)) ∷
  R.rule 4 1 (lookup (domain v1 v2 v3 ∷ [])) (domain (H.bind v0 v1) (H.successor v2) (H.bind v0 v3)) ∷
  R.rule 2 1 (lookup (term v0 v1 ∷ [])) (exposed v0 R.leaf v1) ∷
  R.rule 4 1 (lookup (exposed v1 v2 v3 ∷ [])) (exposed (H.bind v0 v1) (H.successor v2) (function v0 v3)) ∷
  R.rule 2 0 (λ ()) (Equality.head (H.k v0 v1) (H.k-body v0 v1)) ∷
  R.rule 2 0 (λ ()) (Equality.head (H.p v0 v1) (H.p-body v0 v1)) ∷
  R.rule 3 0 (λ ()) (Equality.head (H.s v0 v1 v2) (H.s-body v0 v1 v2)) ∷
  R.rule 1 0 (λ ()) (Equality.head (H.identity-head v0) (H.i1-body v0)) ∷
  R.rule 2 0 (λ ()) (Equality.head (H.i6 v0 v1) (H.i6-body v0 v1)) ∷
  R.rule 2 0 (λ ()) (Equality.head (H.i7 v0 v1) (H.i7-body v0 v1)) ∷
  R.rule 3 0 (λ ()) (Equality.head (H.p3 v0 v1 v2) (H.p3-body v0 v1 v2)) ∷
  R.rule 3 2 (lookup (fixed v0 v1 ∷ term v1 v2 ∷ [])) (Equality.head (tag 7 (fields1 v0)) v2) ∷
  R.rule 4 2 (lookup (fixed v0 v2 ∷ exposed v2 v1 v3 ∷ [])) (Equality.head (tag 8 (fields1 (tag 0 (fields2 v0 v1)))) v3) ∷
  R.rule 7 3 (lookup (fixed v0 v4 ∷ cut v4 v1 v3 v5 ∷ exposed v5 v2 v6 ∷ []))
    (Equality.head (tag 8 (fields1 (tag 1 (fields4 v0 v1 v2 v3)))) v6) ∷
  R.rule 6 3 (lookup (fixed v0 v3 ∷ domain v3 v1 v4 ∷ exposed v4 v2 v5 ∷ []))
    (Equality.head (tag 8 (fields1 (tag 2 (fields3 v0 v1 v2)))) v5) ∷ []

schemas : Tuple R.Rule 67
schemas = E.append Equality.schemas new-schemas
rules : Fin 67 → R.Rule
rules = lookup schemas
