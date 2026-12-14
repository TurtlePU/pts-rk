(** All six offset-renaming constructors, with explicit numeric witnesses
    and head bounds. Original Natural facts provide bounded local indices. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticBinaryConstructors
  ArithmeticClauseFormula ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornConstruction ArithmeticOffsetShiftProgram.
Module ArithmeticOffsetShiftConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticOffsetShiftProgram.ArithmeticOffsetShiftProgram.
Definition head_field G W k d t u i (HB:derives G (Le (query k d t u) W)) : derives G (Le (nth i [k;d;t;u] Zero) W).
Proof. eapply transitive;[apply call_field|exact HB]. Defined.
Definition natural_field G B W R a i j (BW:derives G (Le B W))
 (HN:derives G (ArithmeticCheckerFacts.fact R (Succ B) Natural [a;i])) : derives G (Le (nth j [a;i] Zero) W).
Proof. eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G R (Succ B) Natural [a;i] j HN)|exact BW]. Defined.
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition copy_rule (variable:bool):=if variable then below_rule else sort_rule.
Definition condition (variable:bool) k i:=if variable then Le (Succ i) k else Eq Zero Zero.
Definition copy G variable B W R T k d a i (HM:derives G (model W R (Succ B) T (Succ W)))
 (BW:derives G (Le B W)) (HN:derives G (ArithmeticCheckerFacts.fact R (Succ B) Natural [a;i]))
 (HG:derives G (condition variable k i))
 (HB:derives G (Le (query k d (unary (leaf_tag variable) a) (unary (leaf_tag variable) a)) W)) :
 derives G (fact T (Succ W) k d (unary (leaf_tag variable) a) (unary (leaf_tag variable) a)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (copy_rule variable) (if variable then 1 else 0) W R (Succ B) T (Succ W)
  (fun j=>match j with 0=>k|1=>d|2=>a|_=>i end));
  [destruct variable;reflexivity|exact HM| |destruct variable;apply eq_reflexivity| |destruct variable;apply eq_reflexivity| |apply successor_monotone;exact HB].
 - intros [|[|[|[|j]]]] Hj;try (destruct variable;cbn in Hj;exfalso;lia).
   + exact (head_field G W k d _ _ 0 HB).
   + exact (head_field G W k d _ _ 1 HB).
   + exact (natural_field G B W R a i 0 BW HN).
   + exact (natural_field G B W R a i 1 BW HN).
 - destruct variable;[apply and_intro;[exact HG|apply eq_reflexivity]|apply eq_reflexivity].
 - destruct variable;change (derives G (And (inst (invoke Natural [a;i]) (predicate R (Succ B))) (Eq Zero Zero)));
    rewrite predicate_inst;apply and_intro;[exact HN|apply eq_reflexivity|exact HN|apply eq_reflexivity].
Defined.
Definition above G B W R T k d a i b (HM:derives G (model W R (Succ B) T (Succ W)))
 (BW:derives G (Le B W)) (HN:derives G (ArithmeticCheckerFacts.fact R (Succ B) Natural [a;i]))
 (HV:derives G (ArithmeticCheckerFacts.fact R (Succ B) Natural [b;Add i d])) (HG:derives G (Le k i))
 (HB:derives G (Le (query k d (unary TVar a) (unary TVar b)) W)) : derives G (fact T (Succ W) k d (unary TVar a) (unary TVar b)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program above_rule 2 W R (Succ B) T (Succ W)
  (fun j=>match j with 0=>k|1=>d|2=>a|3=>i|_=>b end));
  [reflexivity|exact HM| |apply eq_reflexivity|apply and_intro;[exact HG|apply eq_reflexivity]|apply eq_reflexivity| |apply successor_monotone;exact HB].
 - intros [|[|[|[|[|j]]]]] Hj;try (cbn in Hj;exfalso;lia).
   + exact (head_field G W k d _ _ 0 HB).
   + exact (head_field G W k d _ _ 1 HB).
   + exact (natural_field G B W R a i 0 BW HN).
   + exact (natural_field G B W R a i 1 BW HN).
   + exact (natural_field G B W R b (Add i d) 0 BW HV).
 - change (derives G (And (inst (invoke Natural [a;i]) (predicate R (Succ B)))
    (And (inst (invoke Natural [b;Add i d]) (predicate R (Succ B))) (Eq Zero Zero))));
   rewrite !predicate_inst;apply and_intro;[exact HN|apply and_intro;[exact HV|apply eq_reflexivity]].
Defined.
Definition node G q W R m T k d a b x y (HM:derives G (model W R m T (Succ W)))
 (HA:derives G (fact T (Succ W) k d a x)) (HB:derives G (fact T (Succ W) (next q k) d b y))
 (HC:derives G (Le (query k d (binary (tag q) a b) (binary (tag q) x y)) W)) :
 derives G (fact T (Succ W) k d (binary (tag q) a b) (binary (tag q) x y)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program (node_rule q) (match q with PiNode=>3|LamNode=>4|AppNode=>5 end) W R m T (Succ W)
  (fun j=>match j with 0=>k|1=>d|2=>a|3=>b|4=>x|_=>y end));
  [destruct q;reflexivity|exact HM| |destruct q;apply eq_reflexivity|destruct q;apply eq_reflexivity| |destruct q;apply eq_reflexivity|apply successor_monotone;exact HC].
 - intros [|[|[|[|[|[|j]]]]]] Hj;try (destruct q;cbn in Hj;exfalso;lia).
   + exact (head_field G W k d _ _ 0 HC).
   + exact (head_field G W k d _ _ 1 HC).
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W k d _ _ 2 HC)].
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W k d _ _ 2 HC)].
   + eapply transitive;[apply forget_successor,first_bound|exact (head_field G W k d _ _ 3 HC)].
   + eapply transitive;[apply forget_successor,second_bound|exact (head_field G W k d _ _ 3 HC)].
 - destruct q;match type of HB with derives _ (fact _ _ ?nk _ _ _) =>
    change (derives G (And (inst (query k d a x) (predicate T (Succ W)))
    (And (inst (query nk d b y) (predicate T (Succ W))) (Eq Zero Zero)))) end;
   rewrite !predicate_inst;apply and_intro;[exact HA|apply and_intro;[exact HB|apply eq_reflexivity]|exact HA|apply and_intro;[exact HB|apply eq_reflexivity]|exact HA|apply and_intro;[exact HB|apply eq_reflexivity]].
Defined.
End ArithmeticOffsetShiftConstructors.
Print Assumptions ArithmeticOffsetShiftConstructors.copy.
Print Assumptions ArithmeticOffsetShiftConstructors.above.
Print Assumptions ArithmeticOffsetShiftConstructors.node.
