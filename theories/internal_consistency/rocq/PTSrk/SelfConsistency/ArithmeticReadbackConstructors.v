(** Literal weak-readback constructors in the existing auxiliary model.
    New query bounds remain explicit; no normalization premise is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
  ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedConstruction ArithmeticReadbackFunctionSyntax
  ArithmeticReadbackNodeCases.
Module ArithmeticReadbackConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition leaf_clause (variable:bool):=if variable then read_variable else read_sort.
Definition leaf G variable W R m T n a (HM:derives G (model W R m T (Succ W)))
  (HF:derives G (ArithmeticCheckerFacts.fact R m Scope [n;unary (leaf_tag variable) a]))
  (HB:derives G (Le (query ReadA [n;unary (leaf_tag variable) a;atom (leaf_tag variable);unary (leaf_tag variable) a]) W)) :
  derives G (fact T (Succ W) ReadA [n;unary (leaf_tag variable) a;atom (leaf_tag variable);unary (leaf_tag variable) a]).
Proof.
  eapply (instance G (leaf_clause variable) (if variable then 15 else 14) W R m T
    (fun i=>match i with 0=>n|_=>a end));
    [destruct variable;reflexivity|exact HM| |destruct variable;apply eq_reflexivity|
      destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity| |exact HB].
  - intros [|[|i]] Hi;try (destruct variable;cbn in Hi;exfalso;lia).
    + eapply transitive;[exact (call_field G (slot ReadA) [n;unary (leaf_tag variable) a;atom (leaf_tag variable);unary (leaf_tag variable) a] 0)|exact HB].
    + eapply transitive;[apply forget_successor,right_bound|].
      eapply transitive;[exact (call_field G (slot ReadA) [n;unary (leaf_tag variable) a;atom (leaf_tag variable);unary (leaf_tag variable) a] 1)|exact HB].
  - destruct variable;match type of HF with derives _ (ArithmeticCheckerFacts.fact _ _ Scope ?args) =>
      change (derives G (And (inst (invoke Scope args) (predicate R m)) (Eq Zero Zero))) end;
      rewrite predicate_inst;apply and_intro;first [exact HF|apply eq_reflexivity].
Defined.
Definition atomic G W R m T n t d v (HM:derives G (model W R m T (Succ W)))
  (HF:derives G (fact T (Succ W) ReadA [n;t;d;v]))
  (HB:derives G (Le (query ReadN [n;t;unary CVar d;v]) W)) :
  derives G (fact T (Succ W) ReadN [n;t;unary CVar d;v]).
Proof.
  eapply (instance G read_atomic 11 W R m T (fun i=>match i with 0=>n|1=>t|2=>d|_=>v end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HB].
  - intros [|[|[|[|i]]]] Hi;try (cbn in Hi;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) (slot ReadA) [n;t;d;v] 0 HF)|
        exact (field_bound G T (Succ W) (slot ReadA) [n;t;d;v] 1 HF)|
        exact (field_bound G T (Succ W) (slot ReadA) [n;t;d;v] 2 HF)|
        exact (field_bound G T (Succ W) (slot ReadA) [n;t;d;v] 3 HF)].
  - change (derives G (And (inst (query ReadA [n;t;d;v]) (predicate T (Succ W))) (Eq Zero Zero))).
    rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
Defined.
Definition node G q W R m T n a b da db x y (HM:derives G (model W R m T (Succ W)))
  (HA:derives G (fact T (Succ W) (op (first_normal q)) [n;a;da;x]))
  (HB:derives G (fact T (Succ W) ReadN [next q n;b;db;y]))
  (HC:derives G (Le (query (op (normal q)) [n;binary (tag q) a b;binary (certificate_tag q) da db;binary (tag q) x y]) W)) :
  derives G (fact T (Succ W) (op (normal q)) [n;binary (tag q) a b;binary (certificate_tag q) da db;binary (tag q) x y]).
Proof.
  eapply (instance G (clause q) (match q with PiNode=>16|LamNode=>12|AppNode=>17 end) W R m T
    (fun i=>match i with 0=>n|1=>a|2=>b|3=>da|4=>db|5=>x|_=>y end));
    [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |
      destruct q;apply eq_reflexivity|exact HC].
  - intros [|[|[|[|[|[|[|i]]]]]]] Hi;try (destruct q;cbn in Hi;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) (slot (op (first_normal q))) [n;a;da;x] 0 HA)|
        exact (field_bound G T (Succ W) (slot (op (first_normal q))) [n;a;da;x] 1 HA)|
        exact (field_bound G T (Succ W) (slot ReadN) [next q n;b;db;y] 1 HB)|
        exact (field_bound G T (Succ W) (slot (op (first_normal q))) [n;a;da;x] 2 HA)|
        exact (field_bound G T (Succ W) (slot ReadN) [next q n;b;db;y] 2 HB)|
        exact (field_bound G T (Succ W) (slot (op (first_normal q))) [n;a;da;x] 3 HA)|
        exact (field_bound G T (Succ W) (slot ReadN) [next q n;b;db;y] 3 HB)].
  - destruct q;
    match type of HA with derives _ (fact _ _ ?oq ?args) =>
      match type of HB with derives _ (fact _ _ ?op ?args2) =>
        change (derives G (And (inst (query oq args) (predicate T (Succ W)))
          (And (inst (query op args2) (predicate T (Succ W))) (Eq Zero Zero))))
      end
    end;rewrite !predicate_inst;apply and_intro;first [exact HA|apply and_intro;[exact HB|apply eq_reflexivity]].
Defined.
End ArithmeticReadbackConstructors.
Print Assumptions ArithmeticReadbackConstructors.leaf.
Print Assumptions ArithmeticReadbackConstructors.atomic.
Print Assumptions ArithmeticReadbackConstructors.node.
