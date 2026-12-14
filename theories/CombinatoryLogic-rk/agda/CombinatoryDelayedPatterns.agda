{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedPatterns where
open import PTSPrelude
import ChurchRuleSyntax as R
import CombinatoryImageRules as I
import CombinatoryIntrinsicRules as Old
private variable n : Nat

base-context base-type base-term base-sub : R.Pattern n → R.Pattern n
base-context g = I.tag 0 (I.fields1 g)
base-type a = I.tag 0 (I.fields1 a)
base-term t = I.tag 0 (I.fields1 t)
base-sub s = I.tag 0 (I.fields1 s)
extend : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
extend g r a = I.tag 1 (I.fields3 g r a)
universe-type universe-term : R.Pattern n → R.Pattern n
universe-type r = I.tag 1 (I.fields1 r)
universe-term r = I.tag 1 (I.fields1 r)
product : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
product a b d e = I.tag 2 (Old.fields4 a b d e)
decode : R.Pattern n → R.Pattern n → R.Pattern n
decode r t = I.tag 3 (I.fields2 r t)
type-action term-action : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
type-action d t s = I.tag 4 (I.fields3 d t s)
term-action d t s = I.tag 4 (I.fields3 d t s)
newest : R.Pattern n
newest = I.tag 2 R.leaf
application : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
application a b d e f x = I.tag 3 (R.node a (R.node b (Old.fields4 d e f x)))
empty-sub identity-sub : R.Pattern n → R.Pattern n
empty-sub g = I.tag 1 (I.fields1 g)
identity-sub g = I.tag 2 (I.fields1 g)
weakening : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
weakening g r a = I.tag 3 (I.fields3 g r a)
pair : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
pair r a s t = I.tag 4 (Old.fields4 r a s t)
compose : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
compose d s t = I.tag 5 (I.fields3 d s t)
singleton : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
singleton g a d x = pair a d (identity-sub g) x

valid-context : R.Pattern n → R.Pattern n
valid-context g = I.tag 40 (I.fields1 g)
formed substitution : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
formed g r a = I.tag 41 (I.fields3 g r a)
substitution g d s = I.tag 43 (I.fields3 g d s)
has : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
has g t r a = I.tag 42 (Old.fields4 g t r a)
context-equal : R.Pattern n → R.Pattern n → R.Pattern n
context-equal g d = I.tag 44 (I.fields2 g d)
type-equal : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
type-equal g a d b e = I.tag 45 (I.fields3 g (I.fields2 a d) (I.fields2 b e))
term-equal : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
term-equal g t a d u b e = I.tag 46 (I.fields3 g (I.fields3 t a d) (I.fields3 u b e))
sub-equal : R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n → R.Pattern n
sub-equal g d s t = I.tag 47 (Old.fields4 g d s t)
