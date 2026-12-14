(** A fixed, derived carrier for all counted worker heads. The cost bound is
    elementary in the source carrier and does not depend on an output code. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticWorkerWorkProgram ArithmeticWorkerWorkPhase ArithmeticWorkerWorkBudget.
Module ArithmeticWorkerWorkBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram.

Definition arity op:=match op with Replace|Apply=>5|Substitute=>6 end.
Definition maximum V:=ArithmeticWorkerWorkBudget.budget (ArithmeticWorkerWorkPhase.ceiling V).
Definition head_limit op V:=query op (repeat V (arity op)) (maximum V).
Definition limit V:=Add (head_limit Replace V) (Add (head_limit Apply V) (head_limit Substitute V)).
Lemma maximum_rename V f : rename_term f (maximum V)=maximum (rename_term f V).
Proof. reflexivity. Qed.
Lemma maximum_subst V f : subst_term f (maximum V)=maximum (subst_term f V).
Proof. reflexivity. Qed.
Lemma head_limit_rename op V f : rename_term f (head_limit op V)=head_limit op (rename_term f V).
Proof. unfold head_limit,query;rewrite invoke_rename,map_app,map_repeat;reflexivity. Qed.
Lemma head_limit_subst op V f : subst_term f (head_limit op V)=head_limit op (subst_term f V).
Proof. unfold head_limit,query;rewrite invoke_subst,map_app,map_repeat;reflexivity. Qed.
Lemma limit_rename V f : rename_term f (limit V)=limit (rename_term f V).
Proof. unfold limit;cbn [rename_term];rewrite !head_limit_rename;reflexivity. Qed.
Lemma limit_subst V f : subst_term f (limit V)=limit (subst_term f V).
Proof. unfold limit;cbn [subst_term];rewrite !head_limit_subst;reflexivity. Qed.
Definition head_cover G op V : derives G (Le (head_limit op V) (limit V)).
Proof. destruct op;[apply extend_right|eapply transitive;[apply extend_right|apply extend_left]|eapply transitive;apply extend_left]. Defined.
Definition source_cover G V : derives G (Le V (limit V)).
Proof. eapply transitive;[exact (call_field G (slot Replace) (repeat V 5++[maximum V]) 0)|apply head_cover]. Defined.
Definition work_cover G V : derives G (Le (maximum V) (limit V)).
Proof. eapply transitive;[exact (call_field G (slot Replace) (repeat V 5++[maximum V]) 5)|apply head_cover]. Defined.
Definition tuple_bound xs : forall G V w b,
 (forall i,i<length xs->derives G (Le (nth i xs Zero) V))->derives G (Le w b)->
 derives G (Le (tuple_term (xs++[w])) (tuple_term (repeat V (length xs)++[b]))).
Proof.
 induction xs as [|x xs IH];intros G V w b HF HW;cbn [length repeat List.app tuple_term].
 - apply pair_monotone;[exact HW|apply reflexive].
 - apply pair_monotone;[exact (HF 0 ltac:(cbn;lia))|].
   apply IH;[intros i Hi;exact (HF (S i) ltac:(cbn;lia))|exact HW].
Defined.
Definition head_bound G op V xs w (HL:length xs=arity op)
 (HF:forall i,i<length xs->derives G (Le (nth i xs Zero) V))
 (HW:derives G (Le w (maximum V))) : derives G (Le (query op xs w) (limit V)).
Proof.
 eapply transitive;[|apply head_cover].
 unfold query,head_limit,invoke;apply pair_monotone;[apply reflexive|].
 rewrite <-HL;apply tuple_bound;assumption.
Defined.
Definition source_field G V R op xs i
 (HF:derives G (ArithmeticCheckerFacts.fact R (Succ V) (slot op) xs)) :
 derives G (Le (nth i xs Zero) V).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G R (Succ V) (slot op) xs i HF). Defined.
Definition counted_head G V R op xs w (HL:length xs=arity op)
 (HF:derives G (ArithmeticCheckerFacts.fact R (Succ V) (slot op) xs))
 (HW:derives G (Le w (maximum V))) : derives G (Le (query op xs w) (limit V)).
Proof. apply head_bound;[exact HL|intros i Hi;eapply source_field;exact HF|exact HW]. Defined.
End ArithmeticWorkerWorkBounds.
