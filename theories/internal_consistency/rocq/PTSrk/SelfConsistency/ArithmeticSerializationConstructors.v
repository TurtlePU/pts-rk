(** Introduce the literal Binary and Code clauses. Every original guard,
    argument and new head bound is retained in these EA deductions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTreeCodes ArithmeticCallBounds ArithmeticCallCongruence
  ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticGroundClauseConstruction ArithmeticSerializationLaws.
Module ArithmeticSerializationConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticGroundClauseConstruction.ArithmeticGroundClauseConstruction.
Definition atom_value tag:=Add (numeral 64) (Mul (numeral 2) (atom tag)).
Definition atom_binary G tag W T (HM:derives G (model W T (Succ W)))
  (HB:derives G (Le (invoke Binary [atom tag;atom_value tag;numeral 6]) W)) :
  derives G (fact T (Succ W) Binary [atom tag;atom_value tag;numeral 6]).
Proof.
  eapply (original_instance G (binary_atom tag) (7+tag_number tag) W T (fun _=>Zero));
    [destruct tag;reflexivity|exact HM| |destruct tag;apply eq_reflexivity|
      destruct tag;apply eq_reflexivity|destruct tag;apply eq_reflexivity|exact HB].
  intros z Hz;destruct tag;cbn in Hz;exfalso;lia.
Defined.
Definition pair_binary G W T a b ba da bb db v (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Binary [a;ba;da])) (HB:derives G (fact T (Succ W) Binary [b;bb;db]))
  (HE:derives G (Eq (Add v (Exp (Succ da))) (Add (Succ (Add ba ba)) (Mul (Exp (Succ da)) bb))))
  (HC:derives G (Le (invoke Binary [pair_term a b;v;Succ (Add da db)]) W)) :
  derives G (fact T (Succ W) Binary [pair_term a b;v;Succ (Add da db)]).
Proof.
  eapply (original_instance G binary_pair 3 W T
    (fun z=>match z with 0=>a|1=>b|2=>v|3=>ba|4=>da|5=>bb|_=>db end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply and_intro;[exact HE|apply eq_reflexivity]| |exact HC].
  - intros [|[|[|[|[|[|[|z]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
    + apply reflects;exact (field_bound G T (Succ W) Binary [a;ba;da] 0 HA).
    + apply reflects;exact (field_bound G T (Succ W) Binary [b;bb;db] 0 HB).
    + eapply transitive;[exact (call_field G Binary [pair_term a b;v;Succ (Add da db)] 1)|exact HC].
    + apply reflects;exact (field_bound G T (Succ W) Binary [a;ba;da] 1 HA).
    + apply reflects;exact (field_bound G T (Succ W) Binary [a;ba;da] 2 HA).
    + apply reflects;exact (field_bound G T (Succ W) Binary [b;bb;db] 1 HB).
    + apply reflects;exact (field_bound G T (Succ W) Binary [b;bb;db] 2 HB).
  - change (derives G (And (inst (invoke Binary [a;ba;da]) (predicate T (Succ W)))
      (And (inst (invoke Binary [b;bb;db]) (predicate T (Succ W))) (Eq Zero Zero)))).
    rewrite !predicate_inst;apply and_intro;[exact HA|apply and_intro;[exact HB|apply eq_reflexivity]].
Defined.
Definition code G W T t b d (HM:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Binary [t;b;d])) (HB:derives G (Le (invoke Code [t]) W)) :
  derives G (fact T (Succ W) Code [t]).
Proof.
  eapply (original_instance G code_bridge 4 W T (fun z=>match z with 0=>t|1=>b|_=>d end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |exact HB].
  - intros [|[|[|z]]] Hz;try (cbn in Hz;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) Binary [t;b;d] 0 HF)|
        exact (field_bound G T (Succ W) Binary [t;b;d] 1 HF)|exact (field_bound G T (Succ W) Binary [t;b;d] 2 HF)].
  - change (derives G (And (inst (invoke Binary [t;b;d]) (predicate T (Succ W))) (Eq Zero Zero))).
    rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
Defined.
End ArithmeticSerializationConstructors.
Print Assumptions ArithmeticSerializationConstructors.atom_binary.
Print Assumptions ArithmeticSerializationConstructors.pair_binary.
Print Assumptions ArithmeticSerializationConstructors.code.
