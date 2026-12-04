(** The two qualified Rocq 9.0 Stdlib spellings used in the vendored PSL
    notation declarations. Both abbreviations elaborate to the 9.2 constants. *)
From Stdlib Require Import Lists.Finite.
Module FinFun.
  Abbreviation Injective := Finite.Injective.
  Abbreviation Surjective := Finite.Surjective.
End FinFun.
