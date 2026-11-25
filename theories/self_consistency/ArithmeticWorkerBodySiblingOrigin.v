(** The small environment of a variable head determines both of the
    already computed results in the worker table. In particular a generated
    lambda and its product classifier can be recovered at the entering
    digit before the application resets its substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticHereditaryFunctionSetup
 ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFunctionality ArithmeticTypedReplacementSyntax
 ArithmeticWorkerBodyHeads ArithmeticWorkerBodyReserve ArithmeticWorkerBodyEnvironment ArithmeticTowerFixedIteration ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticInductionSyntax
 ArithmeticTypedSingleSetup ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep ArithmeticFusedBetaReset ArithmeticHereditaryProgram ArithmeticCallBounds ArithmeticAdditionCancellation.
Module ArithmeticWorkerBodySiblingOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.

Definition frame N:=ArithmeticHereditaryFunctionSetup.HereditaryFunctionParameters
 (syntax_bound N) (worker_bound N) (syntax_table N) (worker_table N).
Definition functional G N (M:derives G (conditions N)) : derives G (ArithmeticHereditaryFunctionSetup.conditions (frame N)).
Proof. apply and_intro;[exact (original_model G N M)|exact (worker_model G N M)]. Defined.
Definition variable G P N Q L r k C n D E a i A F V
 (M:derives G (conditions N)) (H:derives G (ArithmeticJointEnvironment.environment P N Q L r k C n D E))
 (NI:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [a;i]))
 (HK:derives G (Le (Succ i) k)) (HL:derives G (lookup P C i A))
 (HF:derives G (replaced N r n E (unary TVar a) F)) (HV:derives G (replaced N r n E A V)) :
 derives G (And (Le F L) (Le V L)).
Proof.
 pose proof (push 2 L G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 L G _ NI) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
 pose proof (push 2 L G _ HF) as PF;unfold raise in PF;rewrite replaced_rename,ArithmeticArgumentPruning.unary_rename in PF.
 pose proof (push 2 L G _ HV) as PV;unfold raise in PV;rewrite replaced_rename in PV.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 L);[|exact (ArithmeticJointEnvironment.use G P N Q L r k C n D E i A H HK HL)].
 unfold raise;cbn [rename_formula].
 match goal with |-derives (?A0::?Ctx) _=>
  pose proof (ArithmeticHereditaryFunctionLeaves.variable_value _ (frame (up_parameters 2 N)) (up 2 r) (up 2 n)
   (up 2 E) (up 2 a) (up 2 i) (Var 1) (up 2 F) (functional _ _ (under _ _ _ PM)) (under _ _ _ PN)
   (and_left _ _ _ (here Ctx A0)) (under _ _ _ PF)) as EF;
  pose proof (ArithmeticHereditaryFunctionality.replace_unique _ (frame (up_parameters 2 N)) (up 2 r) (up 2 n)
   (up 2 E) (up 2 A) (Var 0) (up 2 V) (functional _ _ (under _ _ _ PM))
   (and_left _ _ _ (and_right _ _ _ (here Ctx A0))) (under _ _ _ PV)) as EV end.
 apply and_intro;[eapply left_equality;[exact EF|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 1 ltac:(lia))]|
 eapply left_equality;[exact EV|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 0 ltac:(lia))]].
Defined.
Definition beta G P N Q H h M b T R i k w J B Z q m CC n D E a ix dom cod Ann t A C U u av bv L
 (models:derives G (conditions N))
 (joint:derives G (ArithmeticJointEnvironment.environment P N Q L (Succ q) m CC n D E))
 (NI:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [a;ix]))
 (HK:derives G (Le (Succ ix) m)) (HL:derives G (lookup P CC ix (binary TPi dom cod)))
 (fun_result:derives G (replaced N (Succ q) n E (unary TVar a) (binary TLam Ann t)))
 (type_result:derives G (replaced N (Succ q) n E (binary TPi dom cod) (binary TPi A C)))
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T)) (HR:derives G (Le (ArithmeticWorkerBodyReserve.room R i (Succ q)) k))
 (top_room:derives G (Le (ArithmeticTowerFixedIteration.advance 90 k) h))
 (DW:derives G (ArithmeticBoundedDigits.digitF T b i w)) (DJ:derives G (ArithmeticBoundedDigits.digitF T b (ArithmeticWorkerBodyReserve.jump R i) J))
 (DB:derives G (ArithmeticBoundedDigits.digitF T b k B)) (DZ:derives G (ArithmeticBoundedDigits.digitF T b (ArithmeticTowerFixedIteration.advance 90 k) Z))
 (worker:derives G (Le Z (worker_bound (ArithmeticTypedSingleSetup.target H))))
 (normal:derives G (Le Z (normal_bound (ArithmeticTypedSingleSetup.target H))))
 (small_env:derives G (Le L w))
 (scope:derives G (Le n w)) (ctx:derives G (Le D w)) (arg:derives G (Le U w))
 (rank:derives G (Le q B)) (env:derives G (Le E B)) (source:derives G (Le (binary TApp (unary TVar a) u) B))
 (IH:derives G (ArithmeticInductionSyntax.before (ArithmeticFusedWorkerRow.property
   (ArithmeticTypedSingleSetup.new_source H) (ArithmeticTypedSingleSetup.target H) J B) (Succ q)))
 (HM:derives G (ArithmeticTypedSingleSetup.conditions H))
 (TU:derives G (ArithmeticTypedEnvironmentSyntax.typing (ArithmeticTypedSingleSetup.source H) n D U A))
 (reset:derives G (ArithmeticFusedBetaReset.lower H q n D Ann t A C U av bv)) :
 derives G (And (ArithmeticFusedWorkerStep.completed (ArithmeticTypedSingleSetup.target H) B q n D Ann t C U)
  (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [Succ q;n;E;binary TApp (unary TVar a) u;B])
   (worker_bound (ArithmeticTypedSingleSetup.target H)))).
Proof.
 pose proof (variable G P N Q L (Succ q) m CC n D E a ix _ _ _ models joint NI HK HL fun_result type_result) as parents.
 assert (HH:derives G (Le k h)).
 { eapply transitive;[|exact top_room];eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (WD:derives G (Le w J)).
 { eapply (ArithmeticWorkerBodyEnvironment.digit_order _ h M b T);[exact HS| | |exact DW|exact DJ].
   - eapply right_equality;[apply symmetry,ArithmeticWorkerBodyReserve.jump_value|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[|exact HH];exact (ArithmeticWorkerBodyReserve.index_limit _ _ _ _ _ (ArithmeticWorkerBodyReserve.next_room _ _ _ _ _ HR)). }
 pose proof (transitive _ _ _ _ small_env WD) as LJ.
 eapply (ArithmeticWorkerBodyHeads.beta_at_rows G H h M b T R i k w J B Z q n D Ann t A C U E (unary TVar a) u av bv);
 [exact HS|exact HR|exact top_room|exact DW|exact DJ|exact DB|exact DZ|exact worker|exact normal|
 exact (transitive _ _ _ _ (and_left _ _ _ parents) LJ)|exact (transitive _ _ _ _ (and_right _ _ _ parents) LJ)|
 exact scope|exact ctx| |exact arg|exact rank|exact env|exact source|exact IH|exact HM|exact TU|exact reset].
 eapply transitive;[exact (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TPi A C))|].
 exact (transitive _ _ _ _ (and_right _ _ _ parents) small_env).
Defined.
End ArithmeticWorkerBodySiblingOrigin.
Print Assumptions ArithmeticWorkerBodySiblingOrigin.variable.
Print Assumptions ArithmeticWorkerBodySiblingOrigin.beta.
