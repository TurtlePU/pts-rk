(** Original list and node clauses used to assemble chosen proof digits. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts ArithmeticNumeralDeductions
 ArithmeticHornProofs ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticGroundClauseConstruction
 ArithmeticCallBounds ArithmeticCallEnvelope ArithmeticRawExponentBudget ArithmeticPairEnvelope ArithmeticNumeralExponent.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticGroundClauseConstruction.ArithmeticGroundClauseConstruction ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Definition row G W R op a b:=derives G(fact R(Succ W)op[a;b]).
Local Ltac local_field := apply ArithmeticDiscreteOrder.reflects;
 match goal with |-derives ?G (Le (Succ ?x) (Succ ?W)) =>
  multimatch goal with p:derives G (fact ?R (Succ W) ?op ?xs) |- _ =>
   first [exact (field_bound G R (Succ W) op xs 0 p)|exact (field_bound G R (Succ W) op xs 1 p)|exact (field_bound G R (Succ W) op xs 2 p)]
  end end.
Definition nil_row G W R (M:derives G (model W R (Succ W)))
 (head:derives G (Le (invoke Children [atom GEmpty;atom GEmpty]) W)):
 row G W R Children (atom GEmpty) (atom GEmpty).
Proof. eapply (original_instance G children_nil 1 W R (fun _=>Zero));try apply eq_reflexivity;try reflexivity;try assumption.
 intros i Hi;apply zero.
Defined.
Definition cons_row G W R c j cs js (M:derives G (model W R (Succ W)))
 (t:row G W R Tree c j) (p:row G W R Children cs js)
 (head:derives G (Le (invoke Children [pair_term c cs;pair_term j js]) W)):
 row G W R Children (pair_term c cs) (pair_term j js).
Proof. unfold row in *.
 eapply (original_instance G children_cons 2 W R (fun i=>match i with 0=>c|1=>cs|2=>j|_=>js end));[reflexivity|exact M| |apply eq_reflexivity|apply eq_reflexivity| |exact head].
 - intros [|[|[|[|i]]]] Hi;try (cbn in Hi;exfalso;lia);local_field.
 - change (derives G (And (inst (invoke Tree [c;j]) (predicate R (Succ W))) (And (inst (invoke Children [cs;js]) (predicate R (Succ W))) (Eq Zero Zero)))).
   rewrite !predicate_inst;repeat first [assumption|apply and_intro|apply eq_reflexivity].
Defined.
Definition tree j r cs:=pair_term j (pair_term r cs).
Definition node_row G W R r j cs js (M:derives G (model W R (Succ W)))
 (a:derives G (fact R (Succ W) Rule [r;j;js])) (p:row G W R Children cs js)
 (head:derives G (Le (invoke Tree [tree j r cs;j]) W)):
 row G W R Tree (tree j r cs) j.
Proof. unfold row in *.
 eapply (original_instance G tree_node 0 W R (fun i=>match i with 0=>j|1=>r|2=>cs|_=>js end));[reflexivity|exact M| |apply eq_reflexivity|apply eq_reflexivity| |exact head].
 - intros [|[|[|[|i]]]] Hi;try (cbn in Hi;exfalso;lia);local_field.
 - change (derives G (And (inst (invoke Rule [r;j;js]) (predicate R (Succ W))) (And (inst (invoke Children [cs;js]) (predicate R (Succ W))) (Eq Zero Zero)))).
   rewrite !predicate_inst;repeat first [assumption|apply and_intro|apply eq_reflexivity].
Defined.
