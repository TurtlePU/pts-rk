(** Equality and carrier facts for the shared bounded worker-count result. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCallArguments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts
 ArithmeticWorkerWorkPhase ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax.
Module ArithmeticWorkerWorkTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallArguments.ArithmeticCallArguments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts
 ArithmeticWorkerWorkBudget.ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds
 ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax.

Definition phase_bound G V R op xs (HF:derives G (source_fact V R op xs)) :
 derives G (Le (phase op V xs) (ArithmeticWorkerWorkPhase.ceiling V)).
Proof.
 destruct op;unfold phase;
 first [apply ArithmeticWorkerWorkPhase.replacement_bound|apply ArithmeticWorkerWorkPhase.application_bound|
 apply ArithmeticWorkerWorkPhase.substitution_bound];eapply source_field;exact HF.
Defined.
Definition work_bound G V R op xs w (HF:derives G (source_fact V R op xs))
 (HW:derives G (Le w (budget (phase op V xs)))) : derives G (Le w (maximum V)).
Proof. eapply transitive;[exact HW|apply ArithmeticWorkerWorkBudget.monotone;eapply phase_bound;exact HF]. Defined.
Definition phase_equal G V op xs ys (HE:derives G (Eq (source op xs) (source op ys))) :
 derives G (Eq (phase op V xs) (phase op V ys)).
Proof.
 pose proof (argument G (slot op) (slot op) xs ys 0 HE) as E0.
 pose proof (argument G (slot op) (slot op) xs ys 3 HE) as E3.
 destruct op;unfold phase,ArithmeticWorkerWorkPhase.replacement,ArithmeticWorkerWorkPhase.application,
 ArithmeticWorkerWorkPhase.substitution,ArithmeticWorkerWorkPhase.base;
 repeat first [apply successor|apply addition|apply multiplication|exact E0|exact E3|apply eq_reflexivity].
Defined.
Definition query_equal G op xs ys w (HL:length xs=length ys)
 (HE:derives G (Eq (source op xs) (source op ys))) : derives G (Eq (query op xs w) (query op ys w)).
Proof.
 apply call_equal;[rewrite !length_app,HL;reflexivity|].
 intros i Hi;destruct (lt_dec i (length xs)) as [H|H].
 - rewrite !app_nth1 by lia;exact (argument G (slot op) (slot op) xs ys i HE).
 - rewrite !app_nth2 by lia;rewrite HL;apply eq_reflexivity.
Defined.
Definition transport G V U T op xs ys (HL:length xs=length ys)
 (HE:derives G (Eq (source op xs) (source op ys))) (HR:derives G (result V U T op xs)) :
 derives G (result V U T op ys).
Proof.
 pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE;unfold source,ArithmeticHereditaryProgram.query in PE;
 rewrite !invoke_rename in PE.
 pose proof (renaming _ _ Datatypes.S (phase_equal G V op xs ys HE)) as PP;cbn [rename_formula] in PP;rewrite !phase_rename in PP.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite result_rename.
 apply (introduce _ _ _ _ _ _ (Var 0)).
 - eapply right_equality;[apply exponential,addition;relax PP|].
   rewrite <-phase_rename.
   eapply and_left;apply here.
 - eapply (ArithmeticCheckerFacts.fact_equal _ (shift_term T) (Succ (shift_term U)) (slot op)
     (map shift_term xs++[Var 0]) (map shift_term ys++[Var 0]));
   [apply query_equal;[rewrite !length_map;exact HL|relax PE]|].
   eapply and_right;apply here.
Defined.
End ArithmeticWorkerWorkTransport.
