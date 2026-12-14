(** Actual EA introduction of every original Shift constructor. New query
    bounds and all numerical witnesses remain explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCallCongruence
  ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
  ArithmeticHornInstanceSyntax ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticLocalAssignments
  ArithmeticGroundClauseConstruction ArithmeticNaturalInjectivity ArithmeticIndexBump.
Module ArithmeticShiftConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundClauseConstruction.ArithmeticGroundClauseConstruction.
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition leaf_clause (variable:bool):=if variable then shift_below else shift_sort.
Definition condition (variable:bool) k i:=if variable then Le (Succ i) k else Eq Zero Zero.
Definition copy G variable W T k a i (HM:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HG:derives G (condition variable k i))
  (HB:derives G (Le (invoke Shift [k;unary (leaf_tag variable) a;unary (leaf_tag variable) a]) W)) :
  derives G (fact T (Succ W) Shift [k;unary (leaf_tag variable) a;unary (leaf_tag variable) a]).
Proof.
  eapply (original_instance G (leaf_clause variable) (if variable then 49 else 48) W T
    (fun z=>match z with 0=>k|1=>a|_=>i end));
    [destruct variable;reflexivity|exact HM| |destruct variable;apply eq_reflexivity| | |exact HB].
  - intros [|[|[|z]]] Hz;try (destruct variable;cbn in Hz;exfalso;lia).
    + eapply transitive;[exact (call_field G Shift [k;unary (leaf_tag variable) a;unary (leaf_tag variable) a] 0)|exact HB].
    + apply reflects;exact (field_bound G T (Succ W) Natural [a;i] 0 HN).
    + apply reflects;exact (field_bound G T (Succ W) Natural [a;i] 1 HN).
  - destruct variable;[apply and_intro;[exact HG|apply eq_reflexivity]|apply eq_reflexivity].
  - destruct variable;change (derives G (And (inst (invoke Natural [a;i]) (predicate T (Succ W))) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;first [exact HN|apply eq_reflexivity].
Defined.
Definition above G W T k a i b (HM:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HS:derives G (fact T (Succ W) Natural [b;Succ i]))
  (HG:derives G (Le k i)) (HB:derives G (Le (invoke Shift [k;unary TVar a;unary TVar b]) W)) :
  derives G (fact T (Succ W) Shift [k;unary TVar a;unary TVar b]).
Proof.
  eapply (original_instance G shift_above 50 W T (fun z=>match z with 0=>k|1=>a|2=>i|_=>b end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply and_intro;[exact HG|apply eq_reflexivity]| |exact HB].
  - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
    + eapply transitive;[exact (call_field G Shift [k;unary TVar a;unary TVar b] 0)|exact HB].
    + apply reflects;exact (field_bound G T (Succ W) Natural [a;i] 0 HN).
    + apply reflects;exact (field_bound G T (Succ W) Natural [a;i] 1 HN).
    + apply reflects;exact (field_bound G T (Succ W) Natural [b;Succ i] 0 HS).
  - change (derives G (And (inst (invoke Natural [a;i]) (predicate T (Succ W)))
      (And (inst (invoke Natural [b;Succ i]) (predicate T (Succ W))) (Eq Zero Zero)))).
    rewrite !predicate_inst;apply and_intro;[exact HN|apply and_intro;[exact HS|apply eq_reflexivity]].
Defined.
Definition variable G W T k a i b j (HM:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HS:derives G (fact T (Succ W) Natural [b;j]))
  (HG:derives G (ArithmeticIndexBump.bump k i j)) (HB:derives G (Le (invoke Shift [k;unary TVar a;unary TVar b]) W)) :
  derives G (fact T (Succ W) Shift [k;unary TVar a;unary TVar b]).
Proof.
  eapply or_elim;[exact HG| |].
  - match goal with |-derives ?C _=>assert (HE:derives C (Eq (unary TVar a) (unary TVar b))) end.
    { unfold unary;apply pair_equal;[apply eq_reflexivity|].
      eapply ArithmeticNaturalInjectivity.natural_injective;[apply under;exact HM|apply under;exact HN|].
      eapply transport;[|apply under;exact HS].
      split;[apply eq_reflexivity|split;[eapply and_right;apply here|exact tt]]. }
    eapply (transport _ _ _ _ [k;unary TVar a;unary TVar a]);
      [split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]]|].
    eapply (copy _ true);[apply under;exact HM|apply under;exact HN|eapply and_left;apply here|].
    eapply (left_equality _ (invoke Shift [k;unary TVar a;unary TVar b])
      (invoke Shift [k;unary TVar a;unary TVar a]) W);[apply symmetry;apply call_equal;
      split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]]|apply under;exact HB].
  - eapply above;[apply under;exact HM|apply under;exact HN| |eapply and_left;apply here|apply under;exact HB].
    eapply transport;[|apply under;exact HS].
    split;[apply eq_reflexivity|split;[eapply and_right;apply here|exact tt]].
Defined.
Definition node G q W T k a b x y (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Shift [k;a;x])) (HB:derives G (fact T (Succ W) Shift [next q k;b;y]))
  (HC:derives G (Le (invoke Shift [k;binary (tag q) a b;binary (tag q) x y]) W)) :
  derives G (fact T (Succ W) Shift [k;binary (tag q) a b;binary (tag q) x y]).
Proof.
  eapply (original_instance G (clause q) (match q with PiNode=>51|LamNode=>52|AppNode=>53 end) W T
    (fun z=>match z with 0=>k|1=>a|2=>b|3=>x|_=>y end));
    [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |exact HC].
  - intros [|[|[|[|[|z]]]]] Hz;try (destruct q;cbn in Hz;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) Shift [k;a;x] 0 HA)|
        exact (field_bound G T (Succ W) Shift [k;a;x] 1 HA)|
        exact (field_bound G T (Succ W) Shift [next q k;b;y] 1 HB)|
        exact (field_bound G T (Succ W) Shift [k;a;x] 2 HA)|
        exact (field_bound G T (Succ W) Shift [next q k;b;y] 2 HB)].
  - destruct q;match type of HB with derives _ (fact _ _ Shift ?args)=>
      change (derives G (And (inst (invoke Shift [k;a;x]) (predicate T (Succ W)))
        (And (inst (invoke Shift args) (predicate T (Succ W))) (Eq Zero Zero)))) end;
      rewrite !predicate_inst;apply and_intro;first [exact HA|apply and_intro;[exact HB|apply eq_reflexivity]].
Defined.
End ArithmeticShiftConstructors.
Print Assumptions ArithmeticShiftConstructors.copy.
Print Assumptions ArithmeticShiftConstructors.variable.
Print Assumptions ArithmeticShiftConstructors.node.
