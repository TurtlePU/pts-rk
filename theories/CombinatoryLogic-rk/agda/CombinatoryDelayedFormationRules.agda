{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedFormationRules where

-- Explicit finite proof certificates for direct scoped formation. The
-- premises are the already encoded independent six-rule grammar and actual
-- expansion witnesses, never Native.Typ, a checker or an evaluator oracle.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import ChurchRuleNotation
open import CombinatoryDelayedPatterns
import CombinatoryDelayedLawRules as Laws
open import CombinatoryDelayedRepresentationRules using (expanded-context; expanded-type; expanded-term; expanded-sub)
import CombinatoryIntrinsicRules as Old
import CombinatoryExpansionRules as E
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; univ)

base-context-extend-schema : R.Rule
base-context-extend-schema = R.rule 3 2
  (lookup (valid-context (base-context v0) ∷ formed (base-context v0) v1 (base-type v2) ∷ []))
  (valid-context (base-context (Old.context-extend v0 v1 v2)))
type-formation-schema : R.Rule
type-formation-schema = R.rule 5 4
  (lookup (valid-context v0 ∷ expanded-context v0 v3 ∷ expanded-type v2 v4 ∷ E.typed v3 v4 (univ v1) ∷ []))
  (formed v0 v1 v2)
term-formation-schema : R.Rule
term-formation-schema = R.rule 7 5
  (lookup (formed v0 v2 v3 ∷ expanded-context v0 v4 ∷ expanded-term v1 v5 ∷ expanded-type v3 v6
    ∷ E.typed v4 v5 v6 ∷ []))
  (has v0 v1 v2 v3)
sub-formation-schema : R.Rule
sub-formation-schema = R.rule 6 6
  (lookup (valid-context v0 ∷ valid-context v1 ∷ expanded-context v0 v3 ∷ expanded-context v1 v4
    ∷ expanded-sub v2 v5 ∷ E.typed-sub v3 v4 v5 ∷ []))
  (substitution v0 v1 v2)

classifier-formation-schema : R.Rule
classifier-formation-schema = R.rule 4 1 (lookup (has v0 v1 v2 v3 ∷ [])) (formed v0 v2 v3)
classifier-equality-schema : R.Rule
classifier-equality-schema = R.rule 7 1 (lookup (term-equal v0 v1 v2 v3 v4 v5 v6 ∷ []))
  (type-equal v0 v2 v3 v5 v6)

context-unfold-schema : R.Rule
context-unfold-schema = R.rule 3 1 (lookup (formed (base-context v0) v1 (base-type v2) ∷ []))
  (context-equal (base-context (Old.context-extend v0 v1 v2)) (extend (base-context v0) v1 (base-type v2)))

new-schemas : Tuple R.Rule 7
new-schemas = base-context-extend-schema ∷ type-formation-schema ∷ term-formation-schema ∷ sub-formation-schema ∷ classifier-formation-schema ∷ classifier-equality-schema ∷ context-unfold-schema ∷ []
schemas : Tuple R.Rule 243
schemas = Extension.append Laws.schemas new-schemas
rules : Fin 243 → R.Rule
rules = lookup schemas

base-context-extend-index : Fin 243
base-context-extend-index = Extension.right 236 fzero
type-formation-index : Fin 243
type-formation-index = Extension.right 236 (fsuc fzero)
term-formation-index : Fin 243
term-formation-index = Extension.right 236 (fsuc (fsuc fzero))
sub-formation-index : Fin 243
sub-formation-index = Extension.right 236 (fsuc (fsuc (fsuc fzero)))
run-base-context-extend : Extension.Action rules base-context-extend-schema
run-base-context-extend = R.apply base-context-extend-index
run-type-formation : Extension.Action rules type-formation-schema
run-type-formation = R.apply type-formation-index
run-term-formation : Extension.Action rules term-formation-schema
run-term-formation = R.apply term-formation-index
run-sub-formation : Extension.Action rules sub-formation-schema
run-sub-formation = R.apply sub-formation-index

classifier-formation-index : Fin 243
classifier-formation-index = Extension.right 236 (fsuc (fsuc (fsuc (fsuc fzero))))
classifier-equality-index : Fin 243
classifier-equality-index = Extension.right 236 (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
run-classifier-formation : Extension.Action rules classifier-formation-schema
run-classifier-formation = R.apply classifier-formation-index
run-classifier-equality : Extension.Action rules classifier-equality-schema
run-classifier-equality = R.apply classifier-equality-index

context-unfold-index : Fin 243
context-unfold-index = Extension.right 236 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
run-context-unfold : Extension.Action rules context-unfold-schema
run-context-unfold = R.apply context-unfold-index
