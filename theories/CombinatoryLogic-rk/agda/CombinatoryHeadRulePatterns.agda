{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHeadRulePatterns where
open import PTSPrelude
import ChurchRuleSyntax as R
import CombinatoryDataTree as D
open import CombinatoryImageRules using (fields1; fields2; fields3; tag; univ; variable-code; app)
open import CombinatoryReadbackRules using (function; product)
private variable n : Nat

successor : R.Pattern n → R.Pattern n
successor t = R.node R.leaf t
bound : Nat → R.Pattern n
bound i = variable-code (R.literal (D.number i))
end : R.Pattern n → R.Pattern n
end t = tag 0 (fields1 t)
bind : R.Pattern n → R.Pattern n → R.Pattern n
bind A ts = tag 1 (fields2 A ts)

k p i6 i7 : R.Pattern n → R.Pattern n → R.Pattern n
k a b = tag 0 (fields2 a b)
p a b = tag 1 (fields2 a b)
i6 a b = tag 4 (fields2 a b)
i7 a b = tag 5 (fields2 a b)
s p3 : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
s a b c = tag 2 (fields3 a b c)
p3 a b c = tag 6 (fields3 a b c)
identity-head : R.Pattern n → R.Pattern n
identity-head a = tag 3 (fields1 a)

k-telescope : R.Pattern n → R.Pattern n → R.Pattern n
k-telescope a b = bind (univ a) (bind (univ b) (bind (bound 1) (bind (bound 1) (end (bound 3)))))
p-telescope : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
p-telescope a b r = bind (univ a) (bind (product (bound 0) (univ b)) (end (univ r)))
s-telescope : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
s-telescope a b c = bind (univ a)
  (bind (product (bound 0) (univ b))
    (bind (product (bound 1) (product (app (bound 1) (bound 0)) (univ c)))
      (bind (product (bound 2) (product (app (bound 2) (bound 0)) (app (app (bound 2) (bound 1)) (bound 0))))
        (bind (product (bound 3) (app (bound 3) (bound 0)))
          (bind (bound 4) (end (app (app (bound 3) (bound 0)) (app (bound 1) (bound 0)))))))))

k-body : R.Pattern n → R.Pattern n → R.Pattern n
k-body a b = function (univ a) (function (univ b) (function (bound 1) (function (bound 1) (bound 1))))
p-body : R.Pattern n → R.Pattern n → R.Pattern n
p-body a b = function (univ a) (function (product (bound 0) (univ b)) (product (bound 1) (app (bound 1) (bound 0))))
s-body : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
s-body a b c = function (univ a)
  (function (product (bound 0) (univ b))
    (function (product (bound 1) (product (app (bound 1) (bound 0)) (univ c)))
      (function (product (bound 2) (product (app (bound 2) (bound 0)) (app (app (bound 2) (bound 1)) (bound 0))))
        (function (product (bound 3) (app (bound 3) (bound 0)))
          (function (bound 4) (app (app (bound 2) (bound 0)) (app (bound 1) (bound 0))))))))

i1-body : R.Pattern n → R.Pattern n
i1-body a = function (univ a) (function (bound 0) (bound 0))
i6-body i7-body : R.Pattern n → R.Pattern n → R.Pattern n
i6-body a b = function (univ a) (product (bound 0) (univ b))
i7-body a b = function (univ a) (function (bound 0) (univ b))
p3-body : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
p3-body a b c = function (univ a) (product (product (bound 0) (univ b)) (univ c))
