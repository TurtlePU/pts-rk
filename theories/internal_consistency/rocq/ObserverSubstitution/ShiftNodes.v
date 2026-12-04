(** Reconstruct the original observer clauses with the same proof bytes.
    Child calls are strict subproofs. The original Shift row supplies both
    shifted subterms, including the annotation of a reconstructed lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticRelativeHornConstruction ArithmeticRelativeHornSyntax
 ArithmeticHornProofs ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticShiftNodeView ArithmeticOperationLeaves
 ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticIndexBump.
From PTSrk.FiniteObservations Require Import ObservationProgram.
From ObserverSubstitution Require Import VariableWitness ShiftResources ShiftLookup ShiftInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation bit P rel xs := (inst (invoke rel xs) (ArithmeticHornInstanceSyntax.predicate (new_table P) (Succ (new_bound P)))).
Local Abbreviation facts := ArithmeticFactTransport.transport.
Local Abbreviation subpart := ArithmeticCallBounds.forget_successor.

Local Ltac inside x t:=first [unify x t;apply reflexive|
 lazymatch t with
 |binary ?tag ?s ?r=>first [eapply (transitive _ _ s _);[inside x s|apply subpart,first_bound]|
                             eapply (transitive _ _ r _);[inside x r|apply subpart,second_bound]]
 |unary ?tag ?s=>eapply (transitive _ _ s _);[inside x s|apply subpart,ArithmeticPairDeductions.right_bound]
 |pair_term ?s ?r=>first [eapply (transitive _ _ s _);[inside x s|apply subpart,ArithmeticPairDeductions.left_bound]|
                          eapply (transitive _ _ r _);[inside x r|apply subpart,ArithmeticPairDeductions.right_bound]]
 end].
Local Ltac pay_field G P op xs pay i:=let t:=eval cbn [nth] in (nth i xs Zero) in
 match goal with |- derives _ (Le ?x _) => eapply (transitive _ _ t _);[inside x t|
  exact (transitive _ _ _ _ (ArithmeticCallBounds.call_field G op xs i) pay)] end.
Local Ltac construct M pay r idx actuals count:=
 lazymatch type of pay with derives ?G (Le (invoke ?rel ?xs) (new_bound ?P)) =>
 eapply (ArithmeticRelativeHornConstruction.instance G program r idx (new_bound P) (raw_table P) (Succ (raw_bound P))
  (new_table P) (Succ (new_bound P)) (fun z=>nth z actuals Zero));
  [reflexivity|component M|let rec split_local n v:=lazymatch n with
    |O=>cbn;lia
    |S ?j=>destruct v as [|v];[let h:=fresh in intro h;cbn [nth];first [pay_field G P rel xs pay 0|pay_field G P rel xs pay 1|pay_field G P rel xs pay 2|pay_field G P rel xs pay 3|pay_field G P rel xs pay 4|match goal with |- ?Z=>fail 3 "local bound" Z end]|split_local j v] end in
    let v:=fresh in intro v;split_local count v|apply eq_reflexivity|apply eq_reflexivity|
   idtac|
   apply eq_reflexivity|apply ArithmeticSuccessorDeductions.successor_monotone;exact pay] end.

Definition write_lam G P a F A b xs q d (M:derives G (models P))
 (pay:derives G (Le (invoke Tree [a;F;binary TLam A b;pair_term xs q;unary CAbstraction d]) (new_bound P)))
 (body:derives G (new P Tree [a;cell F xs;b;q;d])):derives G (new P Tree [a;F;binary TLam A b;pair_term xs q;unary CAbstraction d]).
Proof. construct M pay lam_rule 2 [a;F;A;b;xs;q;d] 7. change (derives G (And (bit P Tree [a;cell F xs;b;q;d]) (Eq Zero Zero)));repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst;repeat first [assumption|apply eq_reflexivity|apply and_intro]. Defined.
Definition write_app G P a F s u q xs d ds (M:derives G (models P))
 (pay:derives G (Le (invoke Tree [a;F;binary TApp s u;q;pair_term xs (pair_term d ds)]) (new_bound P)))
 (domain:derives G (new P Context [xs])) (fn:derives G (new P Tree [a;F;s;pair_term xs q;d]))
 (args:derives G (new P Children [a;F;u;xs;ds])) :
 derives G (new P Tree [a;F;binary TApp s u;q;pair_term xs (pair_term d ds)]).
Proof. construct M pay app_rule 3 [a;F;s;u;q;xs;d;ds] 8. change (derives G (And (bit P Context [xs]) (And (bit P Tree [a;F;s;pair_term xs q;d]) (And (bit P Children [a;F;u;xs;ds]) (Eq Zero Zero)))));repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst;repeat first [assumption|apply eq_reflexivity|apply and_intro]. Defined.
Definition write_nil G P a F u (M:derives G (models P))
 (pay:derives G (Le (invoke Children [a;F;u;atom GEmpty;atom GEmpty]) (new_bound P))):
 derives G (new P Children [a;F;u;atom GEmpty;atom GEmpty]).
Proof. construct M pay args_nil 4 [a;F;u] 3. change (derives G (Eq Zero Zero));repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst;repeat first [assumption|apply eq_reflexivity|apply and_intro]. Defined.
Definition write_cons G P a F u q xs d ds (M:derives G (models P))
 (pay:derives G (Le (invoke Children [a;F;u;pair_term q xs;pair_term d ds]) (new_bound P)))
 (head:derives G (new P Tree [a;F;u;q;d])) (tail:derives G (new P Children [a;F;u;xs;ds])):
 derives G (new P Children [a;F;u;pair_term q xs;pair_term d ds]).
Proof. construct M pay args_cons 5 [a;F;u;q;xs;d;ds] 7. change (derives G (And (bit P Tree [a;F;u;q;d]) (And (bit P Children [a;F;u;xs;ds]) (Eq Zero Zero))));repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst;repeat first [assumption|apply eq_reflexivity|apply and_intro]. Defined.
