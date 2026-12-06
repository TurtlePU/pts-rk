(** One proof covers every source worker clause with no recursive worker call.
    Source-variable indices are preserved, including the variable lookup's
    ignored numeral-decoding field. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticHereditaryProgram
 ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds
 ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport ArithmeticWorkerWorkAssembly.
Module ArithmeticWorkerWorkLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts
 ArithmeticWorkerWorkBudget.ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds
 ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport.ArithmeticWorkerWorkTransport
 ArithmeticWorkerWorkAssembly.ArithmeticWorkerWorkAssembly.

Definition leaf G V R T op args k
 (EK:nth_error program k=Some (make op args (Succ Zero) [] [])) (HL:length args=arity op)
 (EA:map (subst_term (assign (local_count (body (make op args (Succ Zero) [] []))) Var)) args=args)
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<local_count (body (make op args (Succ Zero) [] []))->derives G (Le (Var i) V))
 (HF:derives G (source_fact V R op args)) : derives G (result V (limit V) T op args).
Proof.
 rewrite <-EA; eapply (assemble G V R T op args (Succ Zero) [] [] k Var);
 [exact EK|exact HL|exact HM| | |apply eq_reflexivity|apply eq_reflexivity|apply positive].
 - intros i Hi;eapply transitive;[exact (HB i Hi)|apply source_cover].
 - rewrite EA;exact HF.
Defined.
Definition leaf_branch G V X d R T op qs r args k
 (HQ:length qs=arity op) (HL:length args=arity op) (EH:head (body r)=source op args)
 (EK:nth_error program k=Some (make op args (Succ Zero) [] []))
 (HC:local_count (body (make op args (Succ Zero) [] []))<=local_count (body r))
 (EA:map (subst_term (assign (local_count (body (make op args (Succ Zero) [] []))) Var)) args=args)
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HF:derives G (source_fact V R op qs)) :
 branch r G V X d R (Succ V) (source op qs) (result V (limit V) T op qs).
Proof.
 pose proof (push (local_count (body r)) V G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push (local_count (body r)) V G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF.
 unfold branch,raise;rewrite result_rename,limit_rename.
 match goal with |-derives ?C _=>
 assert (HE:derives C (Eq (head (body r)) (up (local_count (body r)) (source op qs))))
   by (eapply and_left;apply here) end.
 rewrite EH in HE;unfold source,ArithmeticHereditaryProgram.query,up in HE;rewrite invoke_rename in HE.
 eapply (transport _ (up (local_count (body r)) V) (limit (up (local_count (body r)) V))
   (up (local_count (body r)) T) op args (map (fun t=>up (local_count (body r)) t) qs));
 [rewrite length_map,HL,HQ;reflexivity|exact HE|].
 eapply leaf;[exact EK|exact HL|exact EA|apply under;exact PM| |].
 - intros i Hi;apply under,variable_bound;lia.
 - eapply ArithmeticCheckerFacts.fact_equal;[apply symmetry;exact HE|apply under;exact PF].
Defined.
End ArithmeticWorkerWorkLeaves.
