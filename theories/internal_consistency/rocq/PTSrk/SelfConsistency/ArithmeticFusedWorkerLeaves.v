(** The two leaf clauses of normalized typing satisfy the worker row for
    every rank. Source numerals are recovered in the destination even when
    its syntax and source syntax carriers are incomparable. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNumericEnvelopes
 ArithmeticNaturalModelRecovery ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticJointStructuralCases ArithmeticJointApplicationAssembly
 ArithmeticTypedReplacementSyntax ArithmeticFusedWorkerRow.
Module ArithmeticFusedWorkerLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.

Definition setup P N J B:=And (conditions P) (And (conditions N)
 (And (Le J B) (Le (ArithmeticNumericEnvelopes.head_limit B) (syntax_bound N)))).
Definition numeral G P N J B tag a i (HM:derives G (setup P N J B))
 (HB:derives G (Le (unary tag a) B)) (HI:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i])) :
 derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [a;i]).
Proof.
 eapply ArithmeticNaturalModelRecovery.bounded;
 [eapply original_model;eapply and_left;exact HM|eapply original_model;eapply and_left;eapply and_right;exact HM|
  do 3 eapply and_right;exact HM|exact HI|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact HB].
Defined.
Definition replace_fit G N B r n E t v
 (HR:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;t;B]) (worker_bound N)))
 (HV:derives G (Le v B)) : derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;t;v]) (worker_bound N)).
Proof. eapply transitive;[|exact HR].
 unfold ArithmeticHereditaryProgram.query,invoke;do 5 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]);
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HV|apply reflexive]. Defined.
Definition typing_fit G N B n D u V
 (HR:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;B;B]) (normal_bound N)))
 (HU:derives G (Le u B)) (HV:derives G (Le V B)) :
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;u;V]) (normal_bound N)).
Proof. eapply transitive;[|exact HR].
 unfold ArithmeticNormalizedProgram.query,invoke;do 3 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]).
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HU|apply ArithmeticStructuralCallBounds.pair_monotone;[exact HV|apply reflexive]].
Defined.
Definition sort_result G P N J B r k C n D E a i L
 (HM:derives G (setup P N J B)) (HI:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HR:derives G (ArithmeticFusedWorkerRow.room N B r n D E (unary TSort a) (unary TSort (nc 0))))
 (WD:derives G (ArithmeticFusedWorkerRow.wf N n D))
 (HE:derives G (ArithmeticJointEnvironment.environment P N N L r k C n D E)) :
 derives G (ArithmeticTypedReplacementSyntax.result P N B (worker_bound N) (worker_table N) r k C n D E
 (unary TSort a) (unary TSort (nc 0))).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ HM)) as MN.
 pose proof (and_left _ _ _ HR) as BT. pose proof (and_left _ _ _ (and_right _ _ _ HR)) as BA.
 eapply ArithmeticJointStructuralCases.sort;
 [exact MN|exact MN|apply reflexive|apply reflexive|eapply and_left;eapply and_right;exact HE|exact WD|
 exact (numeral G P N J B TSort a i HM BT HI)|exact BT|exact BA| | |].
 - eapply replace_fit;[eapply and_left;do 2 eapply and_right;exact HR|exact BT].
 - eapply replace_fit;[eapply and_left;do 3 eapply and_right;exact HR|exact BA].
 - eapply typing_fit;[do 4 eapply and_right;exact HR|exact BT|exact BA].
Defined.
Definition widen G P N L B r k C n D E t A (HL:derives G (Le L B))
 (HF:derives G (ArithmeticTypedReplacementSyntax.result P N L (worker_bound N) (worker_table N) r k C n D E t A)) :
 derives G (ArithmeticTypedReplacementSyntax.result P N B (worker_bound N) (worker_table N) r k C n D E t A).
Proof.
 pose proof (push 2 L G _ HL) as PH;unfold raise in PH;cbn [rename_formula] in PH.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 L);[|exact HF];unfold raise;rewrite ArithmeticTypedReplacementSyntax.result_rename.
 eapply (ArithmeticJointApplicationAssembly.result_of_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Var 1) (Var 0));
 [eapply transitive;[apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 1 ltac:(lia))|apply under;exact PH]|
  eapply transitive;[apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 0 ltac:(lia))|apply under;exact PH]|apply here].
Defined.
Definition variable_result G P N J B r k C n D E a i A L
 (HM:derives G (setup P N J B)) (HI:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HL:derives G (lookup P C i A)) (HK:derives G (Le (Succ i) k)) (BL:derives G (Le L J))
 (HR:derives G (ArithmeticFusedWorkerRow.room N B r n D E (unary TVar a) A))
 (HE:derives G (ArithmeticJointEnvironment.environment P N N L r k C n D E)) :
 derives G (ArithmeticTypedReplacementSyntax.result P N B (worker_bound N) (worker_table N) r k C n D E (unary TVar a) A).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ HM)) as MN.
 pose proof (transitive _ _ _ _ BL (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HM)))) as LB.
 eapply (widen _ _ _ _ _ _ _ _ _ _ _ _ _ LB).
 eapply ArithmeticJointEnvironment.variable;
 [exact MN|exact MN|apply reflexive|apply reflexive|exact HE|
 exact (numeral G P N J B TVar a i HM (and_left _ _ _ HR) HI)|exact HK|exact HL|].
 eapply replace_fit;[eapply and_left;do 2 eapply and_right;exact HR|exact LB].
Defined.
Definition sort G P N J B r k C n D E a i L (HM:derives G (setup P N J B))
 (HI:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i])) :
 derives G (ArithmeticFusedWorkerRow.point P N J B r k C n D E (unary TSort a) (unary TSort (nc 0)) L).
Proof. do 6 apply imp_intro;eapply (sort_result _ _ _ J _ _ _ _ _ _ _ _ i L);
 [do 6 apply under;exact HM|do 6 apply under;exact HI|do 4 apply under;apply here|apply under,here|apply here]. Defined.
Definition variable G P N J B r k C n D E a i A L (HM:derives G (setup P N J B))
 (HI:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HL:derives G (lookup P C i A)) (HK:derives G (Le (Succ i) k)) :
 derives G (ArithmeticFusedWorkerRow.point P N J B r k C n D E (unary TVar a) A L).
Proof. do 6 apply imp_intro;eapply (variable_result _ _ _ J _ _ _ _ _ _ _ _ i _ L);
 [do 6 apply under;exact HM|do 6 apply under;exact HI|do 6 apply under;exact HL|do 6 apply under;exact HK|
 do 5 apply under;eapply and_left;apply here|do 4 apply under;apply here|apply here]. Defined.
End ArithmeticFusedWorkerLeaves.
Print Assumptions ArithmeticFusedWorkerLeaves.sort.
Print Assumptions ArithmeticFusedWorkerLeaves.variable.
