(** Serialize the original Natural code by its literal zero/positive view. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNaturalFunctionality
  ArithmeticSerializationBounds ArithmeticSerializationSyntax ArithmeticSerializationAtoms ArithmeticPositiveSerialization.
Module ArithmeticNaturalSerialization.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax.
Definition serialize G B R W T t n (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HF:derives G (fact R (Succ B) Natural [t;n])) : derives G (certificate W T t).
Proof.
  eapply or_elim;[exact (ArithmeticNaturalFunctionality.natural_view G B R (Succ B) t n MS HF)| |].
  - eapply input_equal;[apply symmetry;eapply and_left;apply here|].
    apply (ArithmeticSerializationAtoms.atom_certificate _ NZero);[apply under;exact MT|].
    eapply transitive;[apply limit_monotone,zero|apply under;exact HC].
  - eapply ArithmeticPositiveSerialization.serialize;[apply under;exact MS|apply under;exact MT|apply under;exact HC|apply here].
Defined.
End ArithmeticNaturalSerialization.
Print Assumptions ArithmeticNaturalSerialization.serialize.
