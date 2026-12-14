(** Insert a counted clause using derived, rather than supplied, head bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments
 ArithmeticRelativeHornSyntax ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkConstruction
 ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport.
Module ArithmeticWorkerWorkAssembly.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram
 ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts ArithmeticWorkerWorkConstruction.ArithmeticWorkerWorkConstruction
 ArithmeticWorkerWorkBudget.ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds
 ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport.ArithmeticWorkerWorkTransport.
Definition assemble G V R T op xs w rec ext k a
 (EK:nth_error program k=Some (make op xs w rec ext)) (HL:length xs=arity op)
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<local_count (body (make op xs w rec ext))->derives G (Le (a i) (limit V)))
 (HF:derives G (source_fact V R op
   (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) xs)))
 (HR:derives G (values (predicate T (Succ (limit V)))
   (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) rec)))
 (HE:derives G (values (predicate R (Succ V))
   (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) ext)))
 (HW:derives G (Le (subst_term (assign (local_count (body (make op xs w rec ext))) a) w)
   (budget (phase op V (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) xs))))) :
 derives G (result V (limit V) T op
   (map (subst_term (assign (local_count (body (make op xs w rec ext))) a)) xs)).
Proof.
 eapply introduce;[exact HW|].
 eapply realize;[exact EK|exact HM|exact HB|exact HF|exact HR|exact HE|].
 eapply counted_head;[rewrite length_map;exact HL|exact HF|eapply work_bound;[exact HF|exact HW]].
Defined.
End ArithmeticWorkerWorkAssembly.
