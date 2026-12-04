(** Actual binder and application constructors with bounded worker counts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkPhase ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport ArithmeticWorkerWorkAssembly ArithmeticWorkerWorkRecursion.
Module ArithmeticWorkerWorkNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBudget.ArithmeticWorkerWorkBudget ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkTransport.ArithmeticWorkerWorkTransport ArithmeticWorkerWorkAssembly.ArithmeticWorkerWorkAssembly ArithmeticWorkerWorkRecursion.ArithmeticWorkerWorkRecursion.

Definition binder_tag (b:bool):=if b then TPi else TLam.

Definition binder_pi_values G V R T r n E A B x y D w0 w1
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<8->derives G (Le (nth i [r;n;E;A;B;x;y;D] Zero) V))
 (HF:derives G (source_fact V R Replace [r;n;E;binary TPi A B;binary TPi x y]))
 (HE:derives G (ArithmeticHereditaryFacts.fact R (Succ V) ArithmeticHereditaryProgram.EnvShift [E;D]))
 (W0:derives G (Le w0 (budget (phase Replace V [r;n;E;A;x]))))
 (C0:derives G (fact T (Succ (limit V)) Replace [r;n;E;A;x] w0))
 (W1:derives G (Le w1 (budget (phase Replace V [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y]))))
 (C1:derives G (fact T (Succ (limit V)) Replace [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y] w1))
 : derives G (result V (limit V) T Replace [r;n;E;binary TPi A B;binary TPi x y]).
Proof.
 eapply (assemble G V R T Replace [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] (Succ (Add (Var 8) (Var 9))) [query Replace [Var 0;Var 1;Var 2;Var 3;Var 5] (Var 8);query Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] (Var 9)] [ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [Var 2;Var 7]] 2 (fun i=>match i with 0=>r|1=>n|2=>E|3=>A|4=>B|5=>x|6=>y|7=>D|8=>w0|_=>w1 end));
 [reflexivity|reflexivity|exact HM| |exact HF| | |].
 - intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] Hi;try (cbn in Hi;exfalso;lia).
   + eapply transitive;[exact (HB 0 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 1 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 2 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 3 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 4 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 5 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 6 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 7 ltac:(lia))|apply source_cover].
   + eapply count_field;exact C0.
   + eapply count_field;exact C1.
 - change (derives G (And (inst (query Replace [r;n;E;A;x] w0) (predicate T (Succ (limit V)))) (And (inst (query Replace [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y] w1) (predicate T (Succ (limit V)))) (Eq Zero Zero))));rewrite !predicate_inst.
   apply and_intro;[exact C0|].
   apply and_intro;[exact C1|].
   apply eq_reflexivity.
 - change (derives G (And (inst (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [E;D]) (predicate R (Succ V))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact HE|apply eq_reflexivity].
 - change (derives G (Le (Succ (Add w0 w1)) (budget (phase Replace V [r;n;E;binary TPi A B;binary TPi x y]))));rewrite phase_successor.
   eapply (two_calls G (core Replace V [r;n;E;binary TPi A B;binary TPi x y]) (phase Replace V [r;n;E;A;x]) (phase Replace V [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y]) w0 w1).
   + change (derives G (Le (Succ (phase Replace V [r;n;E;A;x])) (phase Replace V [r;n;E;binary TPi A B;binary TPi x y])));apply ArithmeticWorkerWorkPhase.child,first_bound.
   + change (derives G (Le (Succ (phase Replace V [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y])) (phase Replace V [r;n;E;binary TPi A B;binary TPi x y])));apply ArithmeticWorkerWorkPhase.child,second_bound.
   + exact W0.
   + exact W1.
Defined.

Definition binder_lambda_values G V R T r n E A B x y D w0 w1
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<8->derives G (Le (nth i [r;n;E;A;B;x;y;D] Zero) V))
 (HF:derives G (source_fact V R Replace [r;n;E;binary TLam A B;binary TLam x y]))
 (HE:derives G (ArithmeticHereditaryFacts.fact R (Succ V) ArithmeticHereditaryProgram.EnvShift [E;D]))
 (W0:derives G (Le w0 (budget (phase Replace V [r;n;E;A;x]))))
 (C0:derives G (fact T (Succ (limit V)) Replace [r;n;E;A;x] w0))
 (W1:derives G (Le w1 (budget (phase Replace V [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y]))))
 (C1:derives G (fact T (Succ (limit V)) Replace [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y] w1))
 : derives G (result V (limit V) T Replace [r;n;E;binary TLam A B;binary TLam x y]).
Proof.
 eapply (assemble G V R T Replace [Var 0;Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] (Succ (Add (Var 8) (Var 9))) [query Replace [Var 0;Var 1;Var 2;Var 3;Var 5] (Var 8);query Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] (Var 9)] [ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [Var 2;Var 7]] 3 (fun i=>match i with 0=>r|1=>n|2=>E|3=>A|4=>B|5=>x|6=>y|7=>D|8=>w0|_=>w1 end));
 [reflexivity|reflexivity|exact HM| |exact HF| | |].
 - intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]] Hi;try (cbn in Hi;exfalso;lia).
   + eapply transitive;[exact (HB 0 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 1 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 2 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 3 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 4 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 5 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 6 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 7 ltac:(lia))|apply source_cover].
   + eapply count_field;exact C0.
   + eapply count_field;exact C1.
 - change (derives G (And (inst (query Replace [r;n;E;A;x] w0) (predicate T (Succ (limit V)))) (And (inst (query Replace [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y] w1) (predicate T (Succ (limit V)))) (Eq Zero Zero))));rewrite !predicate_inst.
   apply and_intro;[exact C0|].
   apply and_intro;[exact C1|].
   apply eq_reflexivity.
 - change (derives G (And (inst (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [E;D]) (predicate R (Succ V))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact HE|apply eq_reflexivity].
 - change (derives G (Le (Succ (Add w0 w1)) (budget (phase Replace V [r;n;E;binary TLam A B;binary TLam x y]))));rewrite phase_successor.
   eapply (two_calls G (core Replace V [r;n;E;binary TLam A B;binary TLam x y]) (phase Replace V [r;n;E;A;x]) (phase Replace V [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y]) w0 w1).
   + change (derives G (Le (Succ (phase Replace V [r;n;E;A;x])) (phase Replace V [r;n;E;binary TLam A B;binary TLam x y])));apply ArithmeticWorkerWorkPhase.child,first_bound.
   + change (derives G (Le (Succ (phase Replace V [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y])) (phase Replace V [r;n;E;binary TLam A B;binary TLam x y])));apply ArithmeticWorkerWorkPhase.child,second_bound.
   + exact W0.
   + exact W1.
Defined.

Definition application_values G V R T r n E f u x y v w0 w1 w2
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<8->derives G (Le (nth i [r;n;E;f;u;x;y;v] Zero) V))
 (HF:derives G (source_fact V R Replace [r;n;E;binary TApp f u;v]))
 (W0:derives G (Le w0 (budget (phase Replace V [r;n;E;f;x]))))
 (C0:derives G (fact T (Succ (limit V)) Replace [r;n;E;f;x] w0))
 (W1:derives G (Le w1 (budget (phase Replace V [r;n;E;u;y]))))
 (C1:derives G (fact T (Succ (limit V)) Replace [r;n;E;u;y] w1))
 (W2:derives G (Le w2 (budget (phase Apply V [r;n;x;y;v]))))
 (C2:derives G (fact T (Succ (limit V)) Apply [r;n;x;y;v] w2))
 : derives G (result V (limit V) T Replace [r;n;E;binary TApp f u;v]).
Proof.
 eapply (assemble G V R T Replace [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] (Succ (Add (Add (Var 8) (Var 9)) (Var 10))) [query Replace [Var 0;Var 1;Var 2;Var 3;Var 5] (Var 8);query Replace [Var 0;Var 1;Var 2;Var 4;Var 6] (Var 9);query Apply [Var 0;Var 1;Var 5;Var 6;Var 7] (Var 10)] [] 4 (fun i=>match i with 0=>r|1=>n|2=>E|3=>f|4=>u|5=>x|6=>y|7=>v|8=>w0|9=>w1|_=>w2 end));
 [reflexivity|reflexivity|exact HM| |exact HF| | |].
 - intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] Hi;try (cbn in Hi;exfalso;lia).
   + eapply transitive;[exact (HB 0 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 1 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 2 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 3 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 4 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 5 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 6 ltac:(lia))|apply source_cover].
   + eapply transitive;[exact (HB 7 ltac:(lia))|apply source_cover].
   + eapply count_field;exact C0.
   + eapply count_field;exact C1.
   + eapply count_field;exact C2.
 - change (derives G (And (inst (query Replace [r;n;E;f;x] w0) (predicate T (Succ (limit V)))) (And (inst (query Replace [r;n;E;u;y] w1) (predicate T (Succ (limit V)))) (And (inst (query Apply [r;n;x;y;v] w2) (predicate T (Succ (limit V)))) (Eq Zero Zero)))));rewrite !predicate_inst.
   apply and_intro;[exact C0|].
   apply and_intro;[exact C1|].
   apply and_intro;[exact C2|].
   apply eq_reflexivity.
 - apply eq_reflexivity.
 - change (derives G (Le (Succ (Add (Add w0 w1) w2)) (budget (phase Replace V [r;n;E;binary TApp f u;v]))));rewrite phase_successor.
   eapply (three_calls G (core Replace V [r;n;E;binary TApp f u;v]) (phase Replace V [r;n;E;f;x]) (phase Replace V [r;n;E;u;y]) (phase Apply V [r;n;x;y;v]) w0 w1 w2).
   + change (derives G (Le (Succ (phase Replace V [r;n;E;f;x])) (phase Replace V [r;n;E;binary TApp f u;v])));apply ArithmeticWorkerWorkPhase.child,first_bound.
   + change (derives G (Le (Succ (phase Replace V [r;n;E;u;y])) (phase Replace V [r;n;E;binary TApp f u;v])));apply ArithmeticWorkerWorkPhase.child,second_bound.
   + change (derives G (Le (Succ (phase Apply V [r;n;x;y;v])) (phase Replace V [r;n;E;binary TApp f u;v])));apply ArithmeticWorkerWorkPhase.callback.
   + exact W0.
   + exact W1.
   + exact W2.
Defined.
End ArithmeticWorkerWorkNodes.
