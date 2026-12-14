{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryExpansionRules where

-- Finite first-order schemas for the independent expansion certificates.
-- Substitution and weakening are explicit relational premises, including
-- their binder lifts; no native recursive evaluator is a handler primitive.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import ChurchRuleSyntax as R
import ChurchRuleExtension as Extension
open import ChurchRuleNotation
import CombinatoryDataTree as D
import CombinatoryHeadRules as Heads
open import CombinatoryImageRules using (Tuple; []; _∷_; lookup; tag; fields1; fields2; fields3; univ; variable-code; app)
open import CombinatoryReadbackRules using (function; product)
private variable n : Nat

successor : R.Pattern n → R.Pattern n
successor = R.node R.leaf
shift-env : R.Pattern n
shift-env = tag 0 R.leaf
lift-ren single-env lift-sub tuple-env : R.Pattern n → R.Pattern n
lift-ren x = tag 1 (fields1 x)
single-env x = tag 0 (fields1 x)
lift-sub x = tag 1 (fields1 x)
tuple-env x = tag 2 (fields1 x)
ren-lookup renamed sub-lookup replaced context-lookup typed typed-sub : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
ren-lookup e i j = tag 16 (fields3 e i j)
renamed e t u = tag 17 (fields3 e t u)
sub-lookup e i t = tag 18 (fields3 e i t)
replaced e t u = tag 19 (fields3 e t u)
context-lookup g i t = tag 20 (fields3 g i t)
typed g t a = tag 23 (fields3 g t a)
typed-sub g d e = tag 25 (fields3 g d e)
step equal : R.Pattern n → R.Pattern n → R.Pattern n
step t u = tag 21 (fields2 t u)
equal t u = tag 22 (fields2 t u)
wellformed : R.Pattern n → R.Pattern n
wellformed g = tag 24 (fields1 g)

new-schemas : Tuple R.Rule 42
new-schemas =
  R.rule 1 0 (λ ()) (ren-lookup shift-env v0 (successor v0)) ∷
  R.rule 1 0 (λ ()) (ren-lookup (lift-ren v0) R.leaf R.leaf) ∷
  R.rule 3 1 (lookup (ren-lookup v0 v1 v2 ∷ [])) (ren-lookup (lift-ren v0) (successor v1) (successor v2)) ∷
  R.rule 2 0 (λ ()) (renamed v0 (univ v1) (univ v1)) ∷
  R.rule 3 1 (lookup (ren-lookup v0 v1 v2 ∷ [])) (renamed v0 (variable-code v1) (variable-code v2)) ∷
  R.rule 5 2 (lookup (renamed v0 v1 v2 ∷ renamed v0 v3 v4 ∷ [])) (renamed v0 (app v1 v3) (app v2 v4)) ∷
  R.rule 5 2 (lookup (renamed v0 v1 v2 ∷ renamed (lift-ren v0) v3 v4 ∷ [])) (renamed v0 (function v1 v3) (function v2 v4)) ∷
  R.rule 5 2 (lookup (renamed v0 v1 v2 ∷ renamed (lift-ren v0) v3 v4 ∷ [])) (renamed v0 (product v1 v3) (product v2 v4)) ∷
  R.rule 1 0 (λ ()) (sub-lookup (single-env v0) R.leaf v0) ∷
  R.rule 2 0 (λ ()) (sub-lookup (single-env v0) (successor v1) (variable-code v1)) ∷
  R.rule 1 0 (λ ()) (sub-lookup (lift-sub v0) R.leaf (variable-code R.leaf)) ∷
  R.rule 4 2 (lookup (sub-lookup v0 v1 v2 ∷ renamed shift-env v2 v3 ∷ [])) (sub-lookup (lift-sub v0) (successor v1) v3) ∷
  R.rule 2 0 (λ ()) (sub-lookup (tuple-env (R.node v0 v1)) R.leaf v0) ∷
  R.rule 4 1 (lookup (sub-lookup (tuple-env v1) v2 v3 ∷ [])) (sub-lookup (tuple-env (R.node v0 v1)) (successor v2) v3) ∷
  R.rule 2 0 (λ ()) (replaced v0 (univ v1) (univ v1)) ∷
  R.rule 3 1 (lookup (sub-lookup v0 v1 v2 ∷ [])) (replaced v0 (variable-code v1) v2) ∷
  R.rule 5 2 (lookup (replaced v0 v1 v2 ∷ replaced v0 v3 v4 ∷ [])) (replaced v0 (app v1 v3) (app v2 v4)) ∷
  R.rule 5 2 (lookup (replaced v0 v1 v2 ∷ replaced (lift-sub v0) v3 v4 ∷ [])) (replaced v0 (function v1 v3) (function v2 v4)) ∷
  R.rule 5 2 (lookup (replaced v0 v1 v2 ∷ replaced (lift-sub v0) v3 v4 ∷ [])) (replaced v0 (product v1 v3) (product v2 v4)) ∷
  R.rule 3 1 (lookup (renamed shift-env v1 v2 ∷ [])) (context-lookup (R.node v1 v0) R.leaf v2) ∷
  R.rule 5 2 (lookup (context-lookup v0 v2 v3 ∷ renamed shift-env v3 v4 ∷ [])) (context-lookup (R.node v1 v0) (successor v2) v4) ∷
  R.rule 4 1 (lookup (replaced (single-env v2) v1 v3 ∷ [])) (step (app (function v0 v1) v2) v3) ∷
  R.rule 3 1 (lookup (step v0 v1 ∷ [])) (step (app v0 v2) (app v1 v2)) ∷
  R.rule 3 1 (lookup (step v1 v2 ∷ [])) (step (app v0 v1) (app v0 v2)) ∷
  R.rule 3 1 (lookup (step v0 v1 ∷ [])) (step (function v0 v2) (function v1 v2)) ∷
  R.rule 3 1 (lookup (step v1 v2 ∷ [])) (step (function v0 v1) (function v0 v2)) ∷
  R.rule 3 1 (lookup (step v0 v1 ∷ [])) (step (product v0 v2) (product v1 v2)) ∷
  R.rule 3 1 (lookup (step v1 v2 ∷ [])) (step (product v0 v1) (product v0 v2)) ∷
  R.rule 1 0 (λ ()) (equal v0 v0) ∷
  R.rule 2 1 (lookup (step v0 v1 ∷ [])) (equal v0 v1) ∷
  R.rule 2 1 (lookup (equal v0 v1 ∷ [])) (equal v1 v0) ∷
  R.rule 3 2 (lookup (equal v0 v1 ∷ equal v1 v2 ∷ [])) (equal v0 v2) ∷
  R.rule 2 0 (λ ()) (typed v0 (univ v1) (univ R.leaf)) ∷
  R.rule 6 3 (lookup (typed v0 v1 (univ v3) ∷ typed (R.node v1 v0) v2 (univ v4) ∷ Heads.maximum (successor v3) v4 v5 ∷ [])) (typed v0 (product v1 v2) (univ v5)) ∷
  R.rule 3 1 (lookup (context-lookup v0 v1 v2 ∷ [])) (typed v0 (variable-code v1) v2) ∷
  R.rule 5 2 (lookup (typed v0 v1 (univ v4) ∷ typed (R.node v1 v0) v2 v3 ∷ [])) (typed v0 (function v1 v2) (product v1 v3)) ∷
  R.rule 6 3 (lookup (typed v0 v1 (product v3 v4) ∷ typed v0 v2 v3 ∷ replaced (single-env v2) v4 v5 ∷ [])) (typed v0 (app v1 v2) v5) ∷
  R.rule 5 3 (lookup (typed v0 v1 v2 ∷ typed v0 v3 (univ v4) ∷ equal v2 v3 ∷ [])) (typed v0 v1 v3) ∷
  R.rule 0 0 (λ ()) (wellformed R.leaf) ∷
  R.rule 3 2 (lookup (wellformed v0 ∷ typed v0 v1 (univ v2) ∷ [])) (wellformed (R.node v1 v0)) ∷
  R.rule 1 0 (λ ()) (typed-sub v0 R.leaf R.leaf) ∷
  R.rule 6 3 (lookup (typed-sub v0 v1 v2 ∷ replaced (tuple-env v2) v3 v5 ∷ typed v0 v4 v5 ∷ [])) (typed-sub v0 (R.node v3 v1) (R.node v4 v2)) ∷ []

schemas : Tuple R.Rule 109
schemas = Extension.append Heads.schemas new-schemas
rules : Fin 109 → R.Rule
rules = lookup schemas

run-ren-shift : Extension.Action rules (R.rule 1 0 (λ ()) (ren-lookup shift-env v0 (successor v0)))
run-ren-shift = R.apply (Extension.right 67 fzero)

run-ren-zero : Extension.Action rules (R.rule 1 0 (λ ()) (ren-lookup (lift-ren v0) R.leaf R.leaf))
run-ren-zero = R.apply (Extension.right 67 (fsuc fzero))

run-ren-next : Extension.Action rules (R.rule 3 1 (lookup (ren-lookup v0 v1 v2 ∷ [])) (ren-lookup (lift-ren v0) (successor v1) (successor v2)))
run-ren-next = R.apply (Extension.right 67 (fsuc (fsuc fzero)))

run-rename-universe : Extension.Action rules (R.rule 2 0 (λ ()) (renamed v0 (univ v1) (univ v1)))
run-rename-universe = R.apply (Extension.right 67 (fsuc (fsuc (fsuc fzero))))

run-rename-variable : Extension.Action rules (R.rule 3 1 (lookup (ren-lookup v0 v1 v2 ∷ [])) (renamed v0 (variable-code v1) (variable-code v2)))
run-rename-variable = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc fzero)))))

run-rename-application : Extension.Action rules (R.rule 5 2 (lookup (renamed v0 v1 v2 ∷ renamed v0 v3 v4 ∷ [])) (renamed v0 (app v1 v3) (app v2 v4)))
run-rename-application = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))

run-rename-function : Extension.Action rules (R.rule 5 2 (lookup (renamed v0 v1 v2 ∷ renamed (lift-ren v0) v3 v4 ∷ [])) (renamed v0 (function v1 v3) (function v2 v4)))
run-rename-function = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))

run-rename-product : Extension.Action rules (R.rule 5 2 (lookup (renamed v0 v1 v2 ∷ renamed (lift-ren v0) v3 v4 ∷ [])) (renamed v0 (product v1 v3) (product v2 v4)))
run-rename-product = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))

run-single-zero : Extension.Action rules (R.rule 1 0 (λ ()) (sub-lookup (single-env v0) R.leaf v0))
run-single-zero = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))

run-single-next : Extension.Action rules (R.rule 2 0 (λ ()) (sub-lookup (single-env v0) (successor v1) (variable-code v1)))
run-single-next = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))

run-lift-zero : Extension.Action rules (R.rule 1 0 (λ ()) (sub-lookup (lift-sub v0) R.leaf (variable-code R.leaf)))
run-lift-zero = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))

run-lift-next : Extension.Action rules (R.rule 4 2 (lookup (sub-lookup v0 v1 v2 ∷ renamed shift-env v2 v3 ∷ [])) (sub-lookup (lift-sub v0) (successor v1) v3))
run-lift-next = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))

run-tuple-zero : Extension.Action rules (R.rule 2 0 (λ ()) (sub-lookup (tuple-env (R.node v0 v1)) R.leaf v0))
run-tuple-zero = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))

run-tuple-next : Extension.Action rules (R.rule 4 1 (lookup (sub-lookup (tuple-env v1) v2 v3 ∷ [])) (sub-lookup (tuple-env (R.node v0 v1)) (successor v2) v3))
run-tuple-next = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))

run-replace-universe : Extension.Action rules (R.rule 2 0 (λ ()) (replaced v0 (univ v1) (univ v1)))
run-replace-universe = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))

run-replace-variable : Extension.Action rules (R.rule 3 1 (lookup (sub-lookup v0 v1 v2 ∷ [])) (replaced v0 (variable-code v1) v2))
run-replace-variable = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))

run-replace-application : Extension.Action rules (R.rule 5 2 (lookup (replaced v0 v1 v2 ∷ replaced v0 v3 v4 ∷ [])) (replaced v0 (app v1 v3) (app v2 v4)))
run-replace-application = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))

run-replace-function : Extension.Action rules (R.rule 5 2 (lookup (replaced v0 v1 v2 ∷ replaced (lift-sub v0) v3 v4 ∷ [])) (replaced v0 (function v1 v3) (function v2 v4)))
run-replace-function = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))

run-replace-product : Extension.Action rules (R.rule 5 2 (lookup (replaced v0 v1 v2 ∷ replaced (lift-sub v0) v3 v4 ∷ [])) (replaced v0 (product v1 v3) (product v2 v4)))
run-replace-product = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))

run-context-zero : Extension.Action rules (R.rule 3 1 (lookup (renamed shift-env v1 v2 ∷ [])) (context-lookup (R.node v1 v0) R.leaf v2))
run-context-zero = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))

run-context-next : Extension.Action rules (R.rule 5 2 (lookup (context-lookup v0 v2 v3 ∷ renamed shift-env v3 v4 ∷ [])) (context-lookup (R.node v1 v0) (successor v2) v4))
run-context-next = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))

run-beta : Extension.Action rules (R.rule 4 1 (lookup (replaced (single-env v2) v1 v3 ∷ [])) (step (app (function v0 v1) v2) v3))
run-beta = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))

run-step-app-left : Extension.Action rules (R.rule 3 1 (lookup (step v0 v1 ∷ [])) (step (app v0 v2) (app v1 v2)))
run-step-app-left = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))

run-step-app-right : Extension.Action rules (R.rule 3 1 (lookup (step v1 v2 ∷ [])) (step (app v0 v1) (app v0 v2)))
run-step-app-right = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))

run-step-function-left : Extension.Action rules (R.rule 3 1 (lookup (step v0 v1 ∷ [])) (step (function v0 v2) (function v1 v2)))
run-step-function-left = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))

run-step-function-right : Extension.Action rules (R.rule 3 1 (lookup (step v1 v2 ∷ [])) (step (function v0 v1) (function v0 v2)))
run-step-function-right = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))

run-step-product-left : Extension.Action rules (R.rule 3 1 (lookup (step v0 v1 ∷ [])) (step (product v0 v2) (product v1 v2)))
run-step-product-left = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))

run-step-product-right : Extension.Action rules (R.rule 3 1 (lookup (step v1 v2 ∷ [])) (step (product v0 v1) (product v0 v2)))
run-step-product-right = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))

run-equal-refl : Extension.Action rules (R.rule 1 0 (λ ()) (equal v0 v0))
run-equal-refl = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))

run-equal-step : Extension.Action rules (R.rule 2 1 (lookup (step v0 v1 ∷ [])) (equal v0 v1))
run-equal-step = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))

run-equal-sym : Extension.Action rules (R.rule 2 1 (lookup (equal v0 v1 ∷ [])) (equal v1 v0))
run-equal-sym = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))

run-equal-trans : Extension.Action rules (R.rule 3 2 (lookup (equal v0 v1 ∷ equal v1 v2 ∷ [])) (equal v0 v2))
run-equal-trans = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))

run-typing-universe : Extension.Action rules (R.rule 2 0 (λ ()) (typed v0 (univ v1) (univ R.leaf)))
run-typing-universe = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))

run-typing-product : Extension.Action rules (R.rule 6 3 (lookup (typed v0 v1 (univ v3) ∷ typed (R.node v1 v0) v2 (univ v4) ∷ Heads.maximum (successor v3) v4 v5 ∷ [])) (typed v0 (product v1 v2) (univ v5)))
run-typing-product = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))

run-typing-free : Extension.Action rules (R.rule 3 1 (lookup (context-lookup v0 v1 v2 ∷ [])) (typed v0 (variable-code v1) v2))
run-typing-free = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))

run-typing-function : Extension.Action rules (R.rule 5 2 (lookup (typed v0 v1 (univ v4) ∷ typed (R.node v1 v0) v2 v3 ∷ [])) (typed v0 (function v1 v2) (product v1 v3)))
run-typing-function = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))

run-typing-application : Extension.Action rules (R.rule 6 3 (lookup (typed v0 v1 (product v3 v4) ∷ typed v0 v2 v3 ∷ replaced (single-env v2) v4 v5 ∷ [])) (typed v0 (app v1 v2) v5))
run-typing-application = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))

run-typing-conversion : Extension.Action rules (R.rule 5 3 (lookup (typed v0 v1 v2 ∷ typed v0 v3 (univ v4) ∷ equal v2 v3 ∷ [])) (typed v0 v1 v3))
run-typing-conversion = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))

run-wellformed-empty : Extension.Action rules (R.rule 0 0 (λ ()) (wellformed R.leaf))
run-wellformed-empty = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))

run-wellformed-extend : Extension.Action rules (R.rule 3 2 (lookup (wellformed v0 ∷ typed v0 v1 (univ v2) ∷ [])) (wellformed (R.node v1 v0)))
run-wellformed-extend = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))

run-substitution-empty : Extension.Action rules (R.rule 1 0 (λ ()) (typed-sub v0 R.leaf R.leaf))
run-substitution-empty = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))

run-substitution-extend : Extension.Action rules (R.rule 6 3 (lookup (typed-sub v0 v1 v2 ∷ replaced (tuple-env v2) v3 v5 ∷ typed v0 v4 v5 ∷ [])) (typed-sub v0 (R.node v3 v1) (R.node v4 v2)))
run-substitution-extend = R.apply (Extension.right 67 (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))

