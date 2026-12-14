(** Reflection to each enumerated H diagram only needs its finite decision procedure. *)
From Hw Require Import Syntax HSetoidSemantics FullNATInterpretation.
From AppendixA Require FiniteModel.
From FiniteReflection Require Diagram.
From CutTransfer Require Transfer.
From PTSrk.Combinatory Require NativeCanonicity.
From Interpretation_of_R Require DirectRStructural.

Theorem every_level phi m b (h:Transfer.closed_at(Transfer.classifier phi m b)) :
 forall k,Diagram.T.den k 0 (full_nat_translation m phi).
Proof.
 intros k;destruct(FiniteModel.sat_dec k (full_nat_translation m phi) (ModelTruth.Assignment.get k 0)) as [yes|no];[exact yes|].
 destruct h as [t typed]. destruct (@Transfer.refute b _ k no)as [u refutes].
 exfalso;apply (NativeCanonicity.NativeCanonicity.void_empty (PTSrk.Syntax.app u t)).
 exact (DirectRStructural.Structural.arrow_application _ _ _ _ _ refutes typed).
Qed.
Print Assumptions every_level.
