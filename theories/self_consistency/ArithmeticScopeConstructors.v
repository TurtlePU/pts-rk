(** Original Scope clauses introduced by actual finite-model closure. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
  ArithmeticHornInstanceSyntax ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticLocalAssignments ArithmeticGroundClauseConstruction.
Module ArithmeticScopeConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundClauseConstruction.ArithmeticGroundClauseConstruction.
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition leaf_clause (variable:bool):=if variable then scope_variable else scope_sort.
Definition condition (variable:bool) n v:=if variable then Le (Succ v) n else Eq Zero Zero.
Definition leaf G variable W T n a v (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Natural [a;v])) (HC:derives G (condition variable n v))
  (HB:derives G (Le (invoke Scope [n;unary (leaf_tag variable) a]) W)) :
  derives G (fact T (Succ W) Scope [n;unary (leaf_tag variable) a]).
Proof.
  eapply (original_instance G (leaf_clause variable) (if variable then 42 else 41) W T
    (fun i=>match i with 0=>n|1=>a|_=>v end));
    [destruct variable;reflexivity|exact HL| |destruct variable;apply eq_reflexivity| | |exact HB].
  - intros [|[|[|i]]] Hi;try (destruct variable;cbn in Hi;exfalso;lia).
    + eapply transitive;[exact (call_field G Scope [n;unary (leaf_tag variable) a] 0)|exact HB].
    + apply reflects;exact (field_bound G T (Succ W) Natural [a;v] 0 HF).
    + apply reflects;exact (field_bound G T (Succ W) Natural [a;v] 1 HF).
  - destruct variable;cbn [condition] in HC;[apply and_intro;[exact HC|apply eq_reflexivity]|apply eq_reflexivity].
  - destruct variable;change (derives G (And (inst (invoke Natural [a;v]) (predicate T (Succ W))) (Eq Zero Zero)));
      rewrite predicate_inst;apply and_intro;first [exact HF|apply eq_reflexivity].
Defined.
Definition node_clause q:=match q with PiNode=>scope_binder TPi|LamNode=>scope_binder TLam|AppNode=>scope_application end.
Definition node G q W T n a b (HL:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Scope [n;a]))
  (HB:derives G (fact T (Succ W) Scope [next q n;b]))
  (HC:derives G (Le (invoke Scope [n;binary (tag q) a b]) W)) :
  derives G (fact T (Succ W) Scope [n;binary (tag q) a b]).
Proof.
  eapply (original_instance G (node_clause q) (match q with PiNode=>43|LamNode=>44|AppNode=>45 end) W T
    (fun i=>match i with 0=>n|1=>a|_=>b end));
    [destruct q;reflexivity|exact HL| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |exact HC].
  - intros [|[|[|i]]] Hi;try (destruct q;cbn in Hi;exfalso;lia).
    + apply reflects;exact (field_bound G T (Succ W) Scope [n;a] 0 HA).
    + apply reflects;exact (field_bound G T (Succ W) Scope [n;a] 1 HA).
    + apply reflects;exact (field_bound G T (Succ W) Scope [next q n;b] 1 HB).
  - destruct q;match type of HB with derives _ (fact _ _ Scope ?args) =>
      change (derives G (And (inst (invoke Scope [n;a]) (predicate T (Succ W)))
        (And (inst (invoke Scope args) (predicate T (Succ W))) (Eq Zero Zero)))) end;
      rewrite !predicate_inst;apply and_intro;first [exact HA|apply and_intro;[exact HB|apply eq_reflexivity]].
Defined.
End ArithmeticScopeConstructors.
Print Assumptions ArithmeticScopeConstructors.leaf.
Print Assumptions ArithmeticScopeConstructors.node.
