(** Actual one-call beta and substitution constructors with bounded counts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkPhase ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport ArithmeticWorkerWorkAssembly ArithmeticWorkerWorkRecursion.
Module ArithmeticWorkerWorkUnary.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBudget.ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport.ArithmeticWorkerWorkTransport ArithmeticWorkerWorkAssembly.ArithmeticWorkerWorkAssembly ArithmeticWorkerWorkRecursion.ArithmeticWorkerWorkRecursion.

Definition beta_values G V R T r n A t u v w
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<6->derives G (Le (nth i [r;n;A;t;u;v] Zero) V))
 (HF:derives G (source_fact V R Apply [Succ r;n;binary TLam A t;u;v]))
 (HW:derives G (Le w (budget (phase Substitute V [r;Zero;n;t;u;v]))))
 (HC:derives G (fact T (Succ (limit V)) Substitute [r;Zero;n;t;u;v] w)) :
 derives G (result V (limit V) T Apply [Succ r;n;binary TLam A t;u;v]).
Proof.
 eapply (assemble G V R T Apply [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] (Succ (Var 6)) [query Substitute [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] (Var 6)] [] 9 (fun i=>match i with 0=>r|1=>n|2=>A|3=>t|4=>u|5=>v|_=>w end));
 [reflexivity|reflexivity|exact HM| |exact HF| | |].
 - intros [|[|[|[|[|[|[|i]]]]]]] Hi;try (cbn in Hi;exfalso;lia).
   + eapply transitive;[exact (HB 0 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 1 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 2 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 3 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 4 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 5 ltac:(lia))|apply source_cover].
   + eapply count_field;exact HC.
 - change (derives G (And (inst (query Substitute [r;Zero;n;t;u;v] w) (predicate T (Succ (limit V)))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HC|apply eq_reflexivity].
 - apply eq_reflexivity.
 - change (derives G (Le (Succ w) (budget (phase Apply V [Succ r;n;binary TLam A t;u;v]))));rewrite phase_successor.
   eapply (one_call G (core Apply V [Succ r;n;binary TLam A t;u;v]) (phase Substitute V [r;Zero;n;t;u;v]) w);[change (derives G (Le (Succ (phase Substitute V [r;Zero;n;t;u;v])) (phase Apply V [Succ r;n;binary TLam A t;u;v])));apply ArithmeticWorkerWorkPhase.beta;exact (HB 3 ltac:(lia))|exact HW].
Defined.

Definition substitution_values G V R T r m n t u v E w
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<7->derives G (Le (nth i [r;m;n;t;u;v;E] Zero) V))
 (HF:derives G (source_fact V R Substitute [r;m;n;t;u;v]))
 (HE:derives G (ArithmeticHereditaryFacts.fact R (Succ V) ArithmeticHereditaryProgram.Push [m;n;u;E]))
 (HW:derives G (Le w (budget (phase Replace V [r;Add m n;E;t;v]))))
 (HC:derives G (fact T (Succ (limit V)) Replace [r;Add m n;E;t;v] w)) :
 derives G (result V (limit V) T Substitute [r;m;n;t;u;v]).
Proof.
 eapply (assemble G V R T Substitute [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5] (Succ (Var 7)) [query Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] (Var 7)] [ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Push [Var 1;Var 2;Var 4;Var 6]] 10 (fun i=>match i with 0=>r|1=>m|2=>n|3=>t|4=>u|5=>v|6=>E|_=>w end));
 [reflexivity|reflexivity|exact HM| |exact HF| | |].
 - intros [|[|[|[|[|[|[|[|i]]]]]]]] Hi;try (cbn in Hi;exfalso;lia).
   + eapply transitive;[exact (HB 0 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 1 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 2 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 3 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 4 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 5 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 6 ltac:(lia))|apply source_cover].
   + eapply count_field;exact HC.
 - change (derives G (And (inst (query Replace [r;Add m n;E;t;v] w) (predicate T (Succ (limit V)))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HC|apply eq_reflexivity].
 - change (derives G (And (inst (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Push [m;n;u;E]) (predicate R (Succ V))) (Eq Zero Zero)));
   rewrite predicate_inst;apply and_intro;[exact HE|apply eq_reflexivity].
 - change (derives G (Le (Succ w) (budget (phase Substitute V [r;m;n;t;u;v]))));rewrite phase_successor.
   eapply (one_call G (core Substitute V [r;m;n;t;u;v]) (phase Replace V [r;Add m n;E;t;v]) w);[change (derives G (Le (Succ (phase Replace V [r;Add m n;E;t;v])) (phase Substitute V [r;m;n;t;u;v])));apply ArithmeticWorkerWorkPhase.specialized|exact HW].
Defined.
End ArithmeticWorkerWorkUnary.
