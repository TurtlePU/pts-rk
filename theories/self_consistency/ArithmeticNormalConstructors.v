(** Literal normal-form constructors with actual EA proofs and explicit
    carrier bounds. No native syntax tree or semantic model is supplied. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
  ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedConstruction ArithmeticReadbackImageSyntax
  ArithmeticReadbackNodeCases.
Module ArithmeticNormalConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition leaf_clause (variable:bool):=if variable then normal_variable else normal_sort.
Definition leaf G variable W R m T n a (HM:derives G (model W R m T (Succ W)))
  (HF:derives G (ArithmeticCheckerFacts.fact R m Scope [n;unary (leaf_tag variable) a]))
  (HB:derives G (Le (query AtomicNormal [n;unary (leaf_tag variable) a]) W)) :
  derives G (fact T (Succ W) AtomicNormal [n;unary (leaf_tag variable) a]).
Proof.
  eapply (instance G (leaf_clause variable) (if variable then 21 else 20) W R m T
    (fun i=>match i with 0=>n|_=>a end));
    [destruct variable;reflexivity|exact HM| |destruct variable;apply eq_reflexivity|
      destruct variable;apply eq_reflexivity|destruct variable;apply eq_reflexivity| |exact HB].
  - intros [|[|i]] Hi;try (destruct variable;cbn in Hi;exfalso;lia).
    + eapply transitive;[exact (call_field G (slot AtomicNormal) [n;unary (leaf_tag variable) a] 0)|exact HB].
    + eapply transitive;[apply forget_successor,right_bound|].
      eapply transitive;[exact (call_field G (slot AtomicNormal) [n;unary (leaf_tag variable) a] 1)|exact HB].
  - destruct variable;match type of HF with derives _ (ArithmeticCheckerFacts.fact _ _ Scope ?args) =>
      change (derives G (And (inst (invoke Scope args) (predicate R m)) (Eq Zero Zero))) end;
      rewrite predicate_inst;apply and_intro;first [exact HF|apply eq_reflexivity].
Defined.
Definition atomic G W R m T n t (HM:derives G (model W R m T (Succ W)))
  (HF:derives G (fact T (Succ W) AtomicNormal [n;t]))
  (HB:derives G (Le (query Normal [n;t]) W)) : derives G (fact T (Succ W) Normal [n;t]).
Proof.
  eapply (instance G normal_atomic 18 W R m T (fun i=>match i with 0=>n|_=>t end));
    [reflexivity|exact HM| |apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact HB].
  - intros [|[|i]] Hi;try (cbn in Hi;exfalso;lia);apply reflects;
      first [exact (field_bound G T (Succ W) (slot AtomicNormal) [n;t] 0 HF)
            |exact (field_bound G T (Succ W) (slot AtomicNormal) [n;t] 1 HF)].
  - change (derives G (And (inst (query AtomicNormal [n;t]) (predicate T (Succ W))) (Eq Zero Zero))).
    rewrite predicate_inst;apply and_intro;[exact HF|apply eq_reflexivity].
Defined.
Definition node_clause q:=match q with PiNode=>normal_product|LamNode=>normal_lambda|AppNode=>normal_application end.
Definition node G q W R m T n a b (HM:derives G (model W R m T (Succ W)))
  (HA:derives G (fact T (Succ W) (normal_op (first_normal q)) [n;a]))
  (HB:derives G (fact T (Succ W) Normal [next q n;b]))
  (HC:derives G (Le (query (normal_op (normal q)) [n;binary (tag q) a b]) W)) :
  derives G (fact T (Succ W) (normal_op (normal q)) [n;binary (tag q) a b]).
Proof.
  eapply (instance G (node_clause q) (match q with PiNode=>22|LamNode=>19|AppNode=>23 end) W R m T
    (fun i=>match i with 0=>n|1=>a|_=>b end));
    [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |
      destruct q;apply eq_reflexivity|exact HC].
  - intros [|[|[|i]]] Hi;try (destruct q;cbn in Hi;exfalso;lia).
    + apply reflects;exact (field_bound G T (Succ W) (slot (normal_op (first_normal q))) [n;a] 0 HA).
    + apply reflects;exact (field_bound G T (Succ W) (slot (normal_op (first_normal q))) [n;a] 1 HA).
    + apply reflects;exact (field_bound G T (Succ W) (slot Normal) [next q n;b] 1 HB).
  - destruct q;
    match type of HA with derives _ (fact _ _ ?oq ?args) =>
      match type of HB with derives _ (fact _ _ ?op ?args2) =>
        change (derives G (And (inst (query oq args) (predicate T (Succ W)))
          (And (inst (query op args2) (predicate T (Succ W))) (Eq Zero Zero))))
      end
    end;rewrite !predicate_inst;apply and_intro;first [exact HA|apply and_intro;[exact HB|apply eq_reflexivity]].
Defined.
End ArithmeticNormalConstructors.
Print Assumptions ArithmeticNormalConstructors.leaf.
Print Assumptions ArithmeticNormalConstructors.atomic.
Print Assumptions ArithmeticNormalConstructors.node.
