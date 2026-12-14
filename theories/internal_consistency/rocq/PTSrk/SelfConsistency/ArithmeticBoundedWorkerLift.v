(** Constructive replacement under the literal full binder lift. The root
    representation and its depth are data; the next environment, destination
    worker and output Shift are conclusions, with no target-success premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup ArithmeticEnvironmentMapSeed ArithmeticEnvironmentAlignmentSetup ArithmeticLiftedEnvironmentSyntax ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticWorkerRootFirst ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticPolynomialShiftEnvelope ArithmeticBetaRootResources ArithmeticWorkerRootReset ArithmeticTreeCodes ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticWorkerConstructionMode ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerBounds ArithmeticBoundedWorkerOperations ArithmeticBoundedWorker.
Module ArithmeticBoundedWorkerLift.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionMode.ArithmeticWorkerConstructionMode ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax.
Definition envshift P E X:=fact (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) (Succ (range_bound P)) (slot EnvShift) [E;X].
Lemma envshift_rename P E X f : rename_formula f (envshift P E X)=envshift (rename_parameters f P) (rename_term f E) (rename_term f X).
Proof. unfold envshift;rewrite fact_rename;reflexivity. Qed.
Lemma envshift_subst P E X f : subst_formula f (envshift P E X)=envshift (subst_parameters f P) (subst_term f E) (subst_term f X).
Proof. unfold envshift;rewrite fact_subst;reflexivity. Qed.
Definition with_shift G P r n E t v X s (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (NE:derives G (source_environment P n E))
 (HX:derives G (envshift P E X))
 (HR:derives G (rooted P n E (lifted X)))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (shifted P Zero t s)) :
 derives G (replace_witness P r (Succ n) Zero (lifted X) s v).
Proof.
 eapply (ArithmeticBoundedWorker.replace G SameCutoff);[exact HM|exact HF|exact NE|apply zero|exact HR| |exact BS|exact HI].
 eapply ArithmeticEnvironmentAlignmentSetup.base;
 [exact (ArithmeticHereditaryNaturalitySetup.alignment_conditions G (transport P) (transport_conditions G P HM))|apply zero|
  exact (ArithmeticBoundedWorkerBounds.source_field G P Replace _ 2 HM HF)|
  exact (ArithmeticBoundedWorkerOperations.state_bound G P n E (lifted X) HM HR)|].
 exact (ArithmeticEnvironmentMapSeed.from_shift G (ArithmeticHereditaryNaturalitySetup.base (transport P)) E X
  (ArithmeticHereditaryNaturalitySetup.map_conditions G (transport P) (transport_conditions G P HM))
  HX).
Defined.
Definition certificate P r n E v s:=BEx (range_bound P)
 (And (envshift (rename_parameters Datatypes.S P) (shift_term E) (Var 0))
 (And (rooted (rename_parameters Datatypes.S P) (shift_term n) (shift_term E) (lifted (Var 0)))
 (replace_witness (rename_parameters Datatypes.S P) (shift_term r) (Succ (shift_term n)) Zero (lifted (Var 0)) (shift_term s) (shift_term v)))).
Lemma certificate_bounded P r n E v s : bounded (certificate P r n E v s).
Proof. apply bounded_ex,bounded_and;[apply fact_bounded|apply bounded_and;[apply rooted_bounded|apply replace_witness_bounded]]. Qed.
Lemma certificate_rename P r n E v s f : rename_formula f (certificate P r n E v s)=certificate (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f v) (rename_term f s).
Proof.
 unfold certificate,BEx;cbn [rename_formula rename_term];rewrite envshift_rename,rooted_rename,replace_witness_rename;
 rewrite parameters_shift,!rename_shift,!lifted_rename;cbn [rename_term lift_rename];rewrite ?rename_shift;reflexivity.
Qed.
Definition introduce G P r n E v s X
 (HX:derives G (envshift P E X))
 (HR:derives G (rooted P n E (lifted X)))
 (HV:derives G (replace_witness P r (Succ n) Zero (lifted X) s v)) : derives G (certificate P r n E v s).
Proof.
 apply (ex_intro _ _ X);cbn [inst subst_formula subst_term replace_zero];
 rewrite envshift_subst,rooted_subst,replace_witness_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term,lifted_subst.
 apply and_intro;[apply reflects;exact (field_bound G _ _ (slot EnvShift) [E;X] 1 HX)|apply and_intro;[exact HX|apply and_intro;assumption]].
Defined.
Definition first_root G P r n E t v k (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (SE:derives G (fact (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) (Succ (range_bound P)) (slot EnvScope) [n;k;E])) :
 derives G (ArithmeticWorkerRootFirst.certificate (lifts P) (worker_bound P) (root_exponent P)
 (range_bound P) (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) n E).
Proof.
 pose proof (ArithmeticBoundedWorkerOperations.source_field G P Replace _ 2 HF) as BE.
 eapply ArithmeticWorkerRootFirst.construct;
 [exact (lift_conditions G P HM)|exact (ArithmeticHereditaryNaturalitySetup.original_model G (transport P) (transport_conditions G P HM))|
 exact (ArithmeticHereditaryNaturalitySetup.worker_model G (transport P) (transport_conditions G P HM))|
 exact (transport_root_syntax_cover G P HM)|exact (transport_root_worker_cover G P HM)|exact (root_shift_syntax_cover G P HM)|
 exact (initial_lift_cover G P HM)| |exact BE|exact SE| |].
 - eapply transitive;[apply successor_monotone,zero|exact (lift_depth_cover G P HM)].
 - eapply ArithmeticPolynomialShiftEnvelope.below;[exact BE|].
   eapply enlarge;[|exact (source_envelope G P HM)].
   unfold root_exponent,ArithmeticWorkerRootReset.root_exponent.
   eapply transitive;[apply next_increases|eapply transitive;[apply extend_left|apply level_increases]].
 - unfold root_exponent,ArithmeticWorkerRootReset.root_exponent.
   eapply transitive;[apply forget_successor;exact (ArithmeticBetaRootResources.small G (next (log_bound P)) (log_bound P))|apply level_increases].
Defined.
Definition construct G P r n E t v k s (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (NE:derives G (source_environment P n E))
 (SE:derives G (fact (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) (Succ (range_bound P)) (slot EnvScope) [n;k;E]))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (shifted P Zero t s)) : derives G (certificate P r n E v s).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HF) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 pose proof (renaming _ _ S NE) as PN;rewrite source_environment_rename in PN.
 pose proof (renaming _ _ S BS) as PB;cbn [rename_formula] in PB.
 pose proof (renaming _ _ S HI) as PI;rewrite shifted_rename in PI;cbn [rename_term] in PI.
 eapply ex_elim;[exact (first_root G P r n E t v k HM HF SE)|];unfold shift_formula;rewrite certificate_rename.
 eapply introduce;[eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|].
 eapply with_shift;[apply under;exact PM|apply under;exact PF|apply under;exact PN|
 eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|apply under;exact PB|apply under;exact PI].
Defined.
End ArithmeticBoundedWorkerLift.
Print Assumptions ArithmeticBoundedWorkerLift.construct.
