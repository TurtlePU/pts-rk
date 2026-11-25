{-# OPTIONS --cubical --safe --guardedness #-}
module ContextualGraphInterpretation where
open import NativeContextualApplication public using
  (module S; recCon; recTy; recTm; recSub; recRanked;
   type-preservation; substitution-preservation; product-naturality)
module Source = S
