(** Literal trace constructors reuse child bounds whenever possible.
    Only newly formed term bounds and actual query bounds remain explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticReadbackNodeCases ArithmeticPairEnvelope ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds.
Module ArithmeticReadbackTraceConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticReadbackTraceProgram.ArithmeticReadbackTraceProgram.

Definition rule q:=match q with PiNode=>product_rule|LamNode=>lambda_rule|AppNode=>application_rule end.
Lemma node_size q : local_count (body (rule q))=8.
Proof. destruct q;reflexivity. Qed.
Definition leaf G (variable:bool) V T m H e n a (HM:derives G (model V T m H))
 (HF:derives G (ArithmeticCheckerFacts.fact T m (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [n;unary (if variable then TVar else TSort) a;atom (if variable then TVar else TSort);unary (if variable then TVar else TSort) a]))
 (BN:derives G (envelope e n)) (BT:derives G (envelope e (unary (if variable then TVar else TSort) a)))
 (HB:derives G (Le (query false e n (unary (if variable then TVar else TSort) a)
 (atom (if variable then TVar else TSort)) (unary (if variable then TVar else TSort) a)) V)) :
 derives G (fact V H false e n (unary (if variable then TVar else TSort) a)
 (atom (if variable then TVar else TSort)) (unary (if variable then TVar else TSort) a)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (if variable then variable_rule else sort_rule)
 (if variable then 4 else 3) V T m H (Succ V) (fun z=>match z with 0=>e|1=>n|_=>a end));
 [destruct variable;reflexivity|exact HM| |destruct variable;apply eq_reflexivity|
  |destruct variable;apply eq_reflexivity| |apply successor_monotone;exact HB].
 - intros [|[|[|z]]] Hz;try (destruct variable;cbn in Hz;exfalso;lia).
   + eapply transitive;[exact (call_field G (slot false) [e;n;unary (if variable then TVar else TSort) a;
     atom (if variable then TVar else TSort);unary (if variable then TVar else TSort) a] 0)|exact HB].
   + eapply transitive;[exact (call_field G (slot false) [e;n;unary (if variable then TVar else TSort) a;
     atom (if variable then TVar else TSort);unary (if variable then TVar else TSort) a] 1)|exact HB].
   + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|].
     eapply transitive;[exact (call_field G (slot false) [e;n;unary (if variable then TVar else TSort) a;
     atom (if variable then TVar else TSort);unary (if variable then TVar else TSort) a] 2)|exact HB].
 - destruct variable;match type of BT with derives _ (envelope _ ?t)=>
   change (derives G (And (envelope e n) (And (envelope e t) (And (envelope e t) (Eq Zero Zero))))) end;
   repeat first [exact BN|exact BT|apply eq_reflexivity|apply and_intro].
 - destruct variable;match type of HF with derives _ (ArithmeticCheckerFacts.fact _ _ ?op ?xs)=>
   change (derives G (And (inst (invoke op xs) (predicate T m)) (Eq Zero Zero))) end;
   rewrite predicate_inst;apply and_intro;first [exact HF|apply eq_reflexivity].
Defined.
Definition atomic G V T m H e n t d u (HM:derives G (model V T m H))
 (HF:derives G (fact V H false e n t d u))
 (HB:derives G (Le (query true e n t (unary CVar d) u) V)) : derives G (fact V H true e n t (unary CVar d) u).
Proof.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G false V T m H e n t d u HM HF) as BG.
 eapply (ArithmeticRelativeHornConstruction.instance G program atomic_rule 0 V T m H (Succ V)
 (fun z=>match z with 0=>e|1=>n|2=>t|3=>d|_=>u end));
 [reflexivity|exact HM| |apply eq_reflexivity| | |apply eq_reflexivity|apply successor_monotone;exact HB].
 - intros [|[|[|[|[|z]]]]] Hz;try (cbn in Hz;exfalso;lia);apply reflects;
   first [exact (field_bound G H (Succ V) (slot false) [e;n;t;d;u] 0 HF)|exact (field_bound G H (Succ V) (slot false) [e;n;t;d;u] 1 HF)|
    exact (field_bound G H (Succ V) (slot false) [e;n;t;d;u] 2 HF)|exact (field_bound G H (Succ V) (slot false) [e;n;t;d;u] 3 HF)|
    exact (field_bound G H (Succ V) (slot false) [e;n;t;d;u] 4 HF)].
 - change (derives G (And (envelope e n) (And (envelope e t) (And (envelope e u) (Eq Zero Zero))))).
   apply and_intro;[eapply and_left;exact BG|apply and_intro;[eapply and_left;eapply and_right;exact BG|apply and_intro;[eapply and_right;eapply and_right;exact BG|apply eq_reflexivity]]].
 - change (derives G (And (inst (query false e n t d u) (predicate H (Succ V))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
Defined.
Definition node G q V T m H e n a b da db x y (HM:derives G (model V T m H))
 (HA:derives G (fact V H (first_normal q) e n a da x)) (HB:derives G (fact V H true e (ArithmeticBinaryConstructors.next q n) b db y))
 (BS:derives G (envelope e (binary (tag q) a b))) (BT:derives G (envelope e (binary (tag q) x y)))
 (HC:derives G (Le (query (normal q) e n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)) V)) :
 derives G (fact V H (normal q) e n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)).
Proof.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G (first_normal q) V T m H e n a da x HM HA) as BG.
 eapply (ArithmeticRelativeHornConstruction.instance G program (rule q) (match q with PiNode=>5|LamNode=>1|AppNode=>6 end)
 V T m H (Succ V) (fun z=>match z with 0=>e|1=>n|2=>a|3=>b|4=>da|5=>db|6=>x|_=>y end));
 [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|
  | |destruct q;apply eq_reflexivity|apply successor_monotone;exact HC].
 - intros [|[|[|[|[|[|[|[|z]]]]]]]] Hz;try (rewrite node_size in Hz;exfalso;lia);apply reflects;
   first [exact (field_bound G H (Succ V) (slot (first_normal q)) [e;n;a;da;x] 0 HA)|
    exact (field_bound G H (Succ V) (slot (first_normal q)) [e;n;a;da;x] 1 HA)|
    exact (field_bound G H (Succ V) (slot (first_normal q)) [e;n;a;da;x] 2 HA)|
    exact (field_bound G H (Succ V) (slot true) [e;ArithmeticBinaryConstructors.next q n;b;db;y] 2 HB)|
    exact (field_bound G H (Succ V) (slot (first_normal q)) [e;n;a;da;x] 3 HA)|
    exact (field_bound G H (Succ V) (slot true) [e;ArithmeticBinaryConstructors.next q n;b;db;y] 3 HB)|
    exact (field_bound G H (Succ V) (slot (first_normal q)) [e;n;a;da;x] 4 HA)|
    exact (field_bound G H (Succ V) (slot true) [e;ArithmeticBinaryConstructors.next q n;b;db;y] 4 HB)].
 - destruct q;match type of BS with derives _ (envelope _ ?s)=>match type of BT with derives _ (envelope _ ?t)=>
   change (derives G (And (envelope e n) (And (envelope e s) (And (envelope e t) (Eq Zero Zero))))) end end;
   repeat first [exact BS|exact BT|apply eq_reflexivity|eapply and_left;exact BG|apply and_intro].
 - destruct q;match type of HA with derives _ (fact _ _ ?normal _ ?n1 ?a ?da ?x)=>
   match type of HB with derives _ (fact _ _ _ _ ?n2 ?b ?db ?y)=>
   change (derives G (And (inst (query normal e n1 a da x) (predicate H (Succ V)))
   (And (inst (query true e n2 b db y) (predicate H (Succ V))) (Eq Zero Zero)))) end end;
   rewrite !predicate_inst;apply and_intro;first [exact HA|apply and_intro;[exact HB|apply eq_reflexivity]].
Defined.
Definition expansion G V T m H e n t w d u s (HM:derives G (model V T m H))
 (HW:derives G (ArithmeticCheckerFacts.fact T m (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (HF:derives G (fact V H true e n s d u)) (BT:derives G (envelope e t)) (BW:derives G (envelope e w))
 (HB:derives G (Le (query true e n t (binary CConversion w d) u) V)) :
 derives G (fact V H true e n t (binary CConversion w d) u).
Proof.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G true V T m H e n s d u HM HF) as BG.
 eapply (ArithmeticRelativeHornConstruction.instance G program expansion_rule 2 V T m H (Succ V)
 (fun z=>match z with 0=>e|1=>n|2=>t|3=>w|4=>d|5=>u|_=>s end));
 [reflexivity|exact HM| |apply eq_reflexivity| | | |apply successor_monotone;exact HB].
 - intros [|[|[|[|[|[|[|z]]]]]]] Hz;try (cbn in Hz;exfalso;lia).
   + apply reflects;exact (field_bound G H (Succ V) (slot true) [e;n;s;d;u] 0 HF).
   + apply reflects;exact (field_bound G H (Succ V) (slot true) [e;n;s;d;u] 1 HF).
   + eapply transitive;[exact (call_field G (slot true) [e;n;t;binary CConversion w d;u] 2)|exact HB].
   + eapply transitive;[apply forget_successor,first_bound|].
     eapply transitive;[exact (call_field G (slot true) [e;n;t;binary CConversion w d;u] 3)|exact HB].
   + apply reflects;exact (field_bound G H (Succ V) (slot true) [e;n;s;d;u] 3 HF).
   + apply reflects;exact (field_bound G H (Succ V) (slot true) [e;n;s;d;u] 4 HF).
   + apply reflects;exact (field_bound G H (Succ V) (slot true) [e;n;s;d;u] 2 HF).
 - change (derives G (And (envelope e n) (And (envelope e t) (And (envelope e u)
   (And (envelope e w) (And (envelope e s) (Eq Zero Zero))))))).
   repeat first [exact BT|exact BW|apply eq_reflexivity|eapply and_left;exact BG|
    eapply and_left;eapply and_right;exact BG|eapply and_right;eapply and_right;exact BG|apply and_intro].
 - change (derives G (And (inst (query true e n s d u) (predicate H (Succ V))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
 - change (derives G (And (inst (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;w;s]) (predicate T m)) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HW|apply eq_reflexivity].
Defined.
End ArithmeticReadbackTraceConstructors.
Print Assumptions ArithmeticReadbackTraceConstructors.leaf.
Print Assumptions ArithmeticReadbackTraceConstructors.atomic.
Print Assumptions ArithmeticReadbackTraceConstructors.node.
Print Assumptions ArithmeticReadbackTraceConstructors.expansion.
