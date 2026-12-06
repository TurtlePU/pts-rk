(** Literal weak-target and expansion construction in the original
    auxiliary program. Discarded shapes and all external guards are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticBinaryConstructors ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts ArithmeticNormalizedConstruction.
Module ArithmeticWeakReadbackConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts.ArithmeticNormalizedFacts ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction.
Definition beta G V R m T n a b u d e v (HM:derives G (model V R m T (Succ V)))
  (HD:derives G (fact T (Succ V) NShape [d])) (HE:derives G (fact T (Succ V) NShape [e]))
  (HA:derives G (ArithmeticCheckerFacts.fact R m Scope [n;a]))
  (HB:derives G (ArithmeticCheckerFacts.fact R m Scope [Succ n;b]))
  (HU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
  (HS:derives G (ArithmeticCheckerFacts.fact R m Substitute [Zero;u;b;v]))
  (HV:derives G (ArithmeticCheckerFacts.fact R m Scope [n;v]))
  (HC:derives G (Le (query WeakTarget [n;binary TApp (binary TLam a b) u;binary SContract d e;v]) V)) :
  derives G (fact T (Succ V) WeakTarget [n;binary TApp (binary TLam a b) u;binary SContract d e;v]).
Proof.
  eapply (instance G target_beta 9 V R m T (fun i=>match i with 0=>n|1=>a|2=>b|3=>u|4=>d|5=>e|_=>v end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| | |exact HC].
  - intros [|[|[|[|[|[|[|i]]]]]]] Hi;try (cbn in Hi;exfalso;lia).
    + eapply transitive;[exact (call_field G (slot WeakTarget) [n;binary TApp (binary TLam a b) u;binary SContract d e;v] 0)|exact HC].
    + eapply transitive;[apply forget_successor,first_bound|].
      eapply transitive;[apply forget_successor,first_bound|].
      eapply transitive;[exact (call_field G (slot WeakTarget) [n;binary TApp (binary TLam a b) u;binary SContract d e;v] 1)|exact HC].
    + eapply transitive;[apply forget_successor,second_bound|].
      eapply transitive;[apply forget_successor,first_bound|].
      eapply transitive;[exact (call_field G (slot WeakTarget) [n;binary TApp (binary TLam a b) u;binary SContract d e;v] 1)|exact HC].
    + eapply transitive;[apply forget_successor,second_bound|].
      eapply transitive;[exact (call_field G (slot WeakTarget) [n;binary TApp (binary TLam a b) u;binary SContract d e;v] 1)|exact HC].
    + apply reflects;exact (field_bound G T (Succ V) (slot NShape) [d] 0 HD).
    + apply reflects;exact (field_bound G T (Succ V) (slot NShape) [e] 0 HE).
    + eapply transitive;[exact (call_field G (slot WeakTarget) [n;binary TApp (binary TLam a b) u;binary SContract d e;v] 3)|exact HC].
  - change (derives G (And (inst (query NShape [d]) (predicate T (Succ V))) (And (inst (query NShape [e]) (predicate T (Succ V))) (Eq Zero Zero)))).
    rewrite !predicate_inst;apply and_intro;[exact HD|apply and_intro;[exact HE|apply eq_reflexivity]].
  - change (derives G (And (inst (invoke Scope [n;a]) (predicate R m)) (And (inst (invoke Scope [Succ n;b]) (predicate R m))
      (And (inst (invoke Scope [n;u]) (predicate R m)) (And (inst (invoke Substitute [Zero;u;b;v]) (predicate R m))
        (And (inst (invoke Scope [n;v]) (predicate R m)) (Eq Zero Zero))))))).
    rewrite !predicate_inst;repeat first [exact HA|exact HB|exact HU|exact HS|exact HV|apply eq_reflexivity|apply and_intro].
Defined.
Definition function G V R m T n f u d g (HM:derives G (model V R m T (Succ V)))
  (HF:derives G (fact T (Succ V) WeakTarget [n;f;d;g]))
  (HU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
  (HB:derives G (Le (query WeakTarget [n;binary TApp f u;unary SAppLeft d;binary TApp g u]) V)) :
  derives G (fact T (Succ V) WeakTarget [n;binary TApp f u;unary SAppLeft d;binary TApp g u]).
Proof.
  eapply (instance G target_function 10 V R m T (fun i=>match i with 0=>n|1=>f|2=>u|3=>d|_=>g end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| | |exact HB].
  - intros [|[|[|[|[|i]]]]] Hi;try (cbn in Hi;exfalso;lia).
    + apply reflects;exact (field_bound G T (Succ V) (slot WeakTarget) [n;f;d;g] 0 HF).
    + apply reflects;exact (field_bound G T (Succ V) (slot WeakTarget) [n;f;d;g] 1 HF).
    + eapply transitive;[apply forget_successor,second_bound|].
      eapply transitive;[exact (call_field G (slot WeakTarget) [n;binary TApp f u;unary SAppLeft d;binary TApp g u] 1)|exact HB].
    + apply reflects;exact (field_bound G T (Succ V) (slot WeakTarget) [n;f;d;g] 2 HF).
    + apply reflects;exact (field_bound G T (Succ V) (slot WeakTarget) [n;f;d;g] 3 HF).
  - change (derives G (And (inst (query WeakTarget [n;f;d;g]) (predicate T (Succ V))) (Eq Zero Zero))).
    rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
  - change (derives G (And (inst (invoke Scope [n;u]) (predicate R m)) (Eq Zero Zero))).
    rewrite predicate_inst;apply and_intro;[exact HU|apply eq_reflexivity].
Defined.
Definition expand G V R m T n t w d v u (HM:derives G (model V R m T (Succ V)))
  (HW:derives G (fact T (Succ V) WeakTarget [n;t;w;u]))
  (HR:derives G (fact T (Succ V) ReadN [n;u;d;v]))
  (HB:derives G (Le (query ReadN [n;t;binary CConversion w d;v]) V)) :
  derives G (fact T (Succ V) ReadN [n;t;binary CConversion w d;v]).
Proof.
  eapply (instance G read_expand 13 V R m T (fun i=>match i with 0=>n|1=>t|2=>w|3=>d|4=>v|_=>u end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HB].
  - intros [|[|[|[|[|[|i]]]]]] Hi;try (cbn in Hi;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;w;u] 0 HW)|
        exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;w;u] 1 HW)|
        exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;w;u] 2 HW)|
        exact (field_bound G T (Succ V) (slot ReadN) [n;u;d;v] 2 HR)|
        exact (field_bound G T (Succ V) (slot ReadN) [n;u;d;v] 3 HR)|
        exact (field_bound G T (Succ V) (slot WeakTarget) [n;t;w;u] 3 HW)].
  - change (derives G (And (inst (query WeakTarget [n;t;w;u]) (predicate T (Succ V)))
      (And (inst (query ReadN [n;u;d;v]) (predicate T (Succ V))) (Eq Zero Zero)))).
    rewrite !predicate_inst;apply and_intro;[exact HW|apply and_intro;[exact HR|apply eq_reflexivity]].
Defined.
End ArithmeticWeakReadbackConstructors.
Print Assumptions ArithmeticWeakReadbackConstructors.beta.
Print Assumptions ArithmeticWeakReadbackConstructors.function.
Print Assumptions ArithmeticWeakReadbackConstructors.expand.
