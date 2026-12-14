(** One larger original model accommodates all insertion links exposed by
    source-bounded substitution facts. The same carrier is reused recursively. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticModelCarrier ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticShiftCompletion.
Module ArithmeticInterchangeCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors.
Definition limit B:=invoke Shift [B;B;B].
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit;rewrite invoke_rename;reflexivity. Qed.
Definition carrier_bound G B W (HC:derives G (Le (limit B) W)) : derives G (Le B W).
Proof. eapply transitive;[exact (call_field G Shift [B;B;B] 0)|exact HC]. Defined.
Definition head_bound G B W k u v (HC:derives G (Le (limit B) W))
  (HK:derives G (Le k B)) (HU:derives G (Le u B)) (HV:derives G (Le v B)) : derives G (Le (invoke Shift [k;u;v]) W).
Proof.
  eapply transitive;[|exact HC].
  apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HK|apply pair_monotone;[exact HU|apply pair_monotone;[exact HV|apply reflexive]]]].
Defined.
Definition lift_fact G B W S T op xs (HC:derives G (Le (limit B) W))
  (HS:derives G (model B S (Succ B))) (HT:derives G (model W T (Succ W)))
  (HF:derives G (fact S (Succ B) op xs)) : derives G (fact T (Succ W) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G B W S T op xs (carrier_bound G B W HC) HS HT HF). Defined.
Definition complete_link G q B W S T k u v a b (HC:derives G (Le (limit B) W))
  (HS:derives G (model B S (Succ B))) (HT:derives G (model W T (Succ W)))
  (HK:derives G (Le (Succ k) B)) (HA:derives G (Le a B)) (HB:derives G (Le b B))
  (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HL:derives G (link q S (Succ B) u a)) (HR:derives G (link q S (Succ B) v b)) :
  derives G (fact T (Succ W) Shift [next q k;a;b]).
Proof.
  destruct q;cbn [link next] in *.
  - eapply ArithmeticShiftCompletion.shift_complete;[exact HT|apply zero|exact HV| | |].
    + exact (lift_fact G B W S T Shift [Zero;v;b] HC HS HT HR).
    + exact (lift_fact G B W S T Shift [Zero;u;a] HC HS HT HL).
    + eapply head_bound;eassumption.
  - eapply ArithmeticShiftCompletion.shift_complete;[exact HT|apply zero|exact HV| | |].
    + exact (lift_fact G B W S T Shift [Zero;v;b] HC HS HT HR).
    + exact (lift_fact G B W S T Shift [Zero;u;a] HC HS HT HL).
    + eapply head_bound;eassumption.
  - eapply transport;[|exact HV].
    split;[apply eq_reflexivity|split;[exact HL|split;[exact HR|exact tt]]].
Defined.
End ArithmeticInterchangeCarrier.
Print Assumptions ArithmeticInterchangeCarrier.complete_link.
