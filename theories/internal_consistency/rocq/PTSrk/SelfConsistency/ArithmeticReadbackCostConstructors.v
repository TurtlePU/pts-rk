(** Literal arithmetic construction of the exact readback-expansion measure. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticReadbackNodeCases ArithmeticReadbackCostProgram.
Module ArithmeticReadbackCostConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
 ArithmeticReadbackCostProgram.ArithmeticReadbackCostProgram.
Definition rule q:=match q with PiNode=>product_rule|LamNode=>lambda_rule|AppNode=>application_rule end.
Lemma node_size q : local_count (body (rule q))=4.
Proof. destruct q;reflexivity. Qed.
Definition leaf G (variable:bool) V T m H (HM:derives G (model V T m H))
 (HB:derives G (Le (query false (atom (if variable then TVar else TSort)) Zero) V)) :
 derives G (fact V H false (atom (if variable then TVar else TSort)) Zero).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (if variable then variable_rule else sort_rule)
 (if variable then 4 else 3) V T m H (Succ V) (fun _=>Zero));
 [destruct variable;reflexivity|exact HM| |destruct variable;apply eq_reflexivity|
  destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity|
  destruct variable;apply eq_reflexivity|apply successor_monotone;exact HB].
 intros i Hi;destruct variable;cbn in Hi;exfalso;lia.
Defined.
Definition atomic G V T m H d j (HM:derives G (model V T m H))
 (HF:derives G (fact V H false d j))
 (HB:derives G (Le (query true (unary CVar d) j) V)) : derives G (fact V H true (unary CVar d) j).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program atomic_rule 0 V T m H (Succ V)
 (fun z=>match z with 0=>d|_=>j end));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|apply successor_monotone;exact HB].
 - intros [|[|i]] Hi;try (cbn in Hi;exfalso;lia);apply reflects;
   first [exact (field_bound G H (Succ V) (slot false) [d;j] 0 HF)|exact (field_bound G H (Succ V) (slot false) [d;j] 1 HF)].
 - change (derives G (And (inst (query false d j) (predicate H (Succ V))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
Defined.
Definition node G q V T m H a b i j (HM:derives G (model V T m H))
 (HA:derives G (fact V H (first_normal q) a i)) (HB:derives G (fact V H true b j))
 (HC:derives G (Le (query (normal q) (binary (certificate_tag q) a b) (Add i j)) V)) :
 derives G (fact V H (normal q) (binary (certificate_tag q) a b) (Add i j)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (rule q) (match q with PiNode=>5|LamNode=>1|AppNode=>6 end)
 V T m H (Succ V) (fun z=>match z with 0=>a|1=>b|2=>i|_=>j end));
 [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity|
  |destruct q;apply eq_reflexivity|apply successor_monotone;exact HC].
 - intros [|[|[|[|z]]]] Hz;try (rewrite node_size in Hz;exfalso;lia);apply reflects;
   first [exact (field_bound G H (Succ V) (slot (first_normal q)) [a;i] 0 HA)|
    exact (field_bound G H (Succ V) (slot true) [b;j] 0 HB)|
    exact (field_bound G H (Succ V) (slot (first_normal q)) [a;i] 1 HA)|
    exact (field_bound G H (Succ V) (slot true) [b;j] 1 HB)].
 - destruct q;match type of HA with derives _ (fact _ _ ?normal _ _) =>
   change (derives G (And (inst (query normal a i) (predicate H (Succ V)))
   (And (inst (query true b j) (predicate H (Succ V))) (Eq Zero Zero)))) end;
   rewrite !predicate_inst;apply and_intro;first [exact HA|apply and_intro;[exact HB|apply eq_reflexivity]].
Defined.
Definition expansion G V T m H w d j (HM:derives G (model V T m H))
 (HF:derives G (fact V H true d j))
 (HB:derives G (Le (query true (binary CConversion w d) (Succ j)) V)) :
 derives G (fact V H true (binary CConversion w d) (Succ j)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program expansion_rule 2 V T m H (Succ V)
 (fun z=>match z with 0=>w|1=>d|_=>j end));
 [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|apply successor_monotone;exact HB].
 - intros [|[|[|z]]] Hz;try (cbn in Hz;exfalso;lia).
   + eapply transitive;[apply forget_successor,first_bound|].
     eapply transitive;[exact (call_field G (slot true) [binary CConversion w d;Succ j] 0)|exact HB].
   + apply reflects;exact (field_bound G H (Succ V) (slot true) [d;j] 0 HF).
   + apply reflects;exact (field_bound G H (Succ V) (slot true) [d;j] 1 HF).
 - change (derives G (And (inst (query true d j) (predicate H (Succ V))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
Defined.
End ArithmeticReadbackCostConstructors.
Print Assumptions ArithmeticReadbackCostConstructors.leaf.
Print Assumptions ArithmeticReadbackCostConstructors.atomic.
Print Assumptions ArithmeticReadbackCostConstructors.node.
Print Assumptions ArithmeticReadbackCostConstructors.expansion.
