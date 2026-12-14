(** Constructive replacement under the literal full binder lift. The root
    representation and its depth are data; the next environment, destination
    worker and output Shift are conclusions, with no target-success premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup ArithmeticEnvironmentMapSeed ArithmeticEnvironmentAlignmentSetup ArithmeticLiftedEnvironmentSyntax ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentNext ArithmeticWorkerEnvironmentState ArithmeticWorkerConstructionMode ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionOperations ArithmeticWorkerConstruction.
Module ArithmeticWorkerConstructionLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionMode.ArithmeticWorkerConstructionMode ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition with_shift G P r n E t v X s (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (NE:derives G (source_environment P n E))
 (HX:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (lifts P) E X))
 (HR:derives G (rooted P n (lifted X)))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (shifted P Zero t s)) :
 derives G (replace_witness P r (Succ n) Zero (lifted X) s v).
Proof.
 eapply (ArithmeticWorkerConstruction.replace G SameCutoff);[exact HM|exact HF|exact NE|apply zero|exact HR| |exact BS|exact HI].
 eapply ArithmeticEnvironmentAlignmentSetup.base;
 [exact (ArithmeticHereditaryNaturalitySetup.alignment_conditions G (transport P) (transport_conditions G P HM))|apply zero|
  exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 2 HM HF)|
  exact (ArithmeticWorkerConstructionOperations.state_bound G P n (lifted X) HM HR)|].
 exact (ArithmeticEnvironmentMapSeed.from_shift G (ArithmeticHereditaryNaturalitySetup.base (transport P)) E X
  (ArithmeticHereditaryNaturalitySetup.map_conditions G (transport P) (transport_conditions G P HM))
  (ArithmeticWorkerConstructionOperations.export_lift G P EnvShift _ HM HX)).
Defined.
Lemma lift_parameters_rename P f :
 ArithmeticIteratedEnvironmentSetup.rename_parameters f (lifts P)=lifts (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma lift_parameters_subst P f :
 ArithmeticIteratedEnvironmentSetup.subst_parameters f (lifts P)=lifts (subst_parameters f P).
Proof. reflexivity. Qed.
Definition certificate P r n E v s:=BEx (ArithmeticIteratedEnvironmentSetup.target_bound (lifts P))
 (And (ArithmeticIteratedEnvironmentSyntax.envshift (lifts (rename_parameters Datatypes.S P)) (shift_term E) (Var 0))
 (And (rooted (rename_parameters Datatypes.S P) (shift_term n) (lifted (Var 0)))
 (replace_witness (rename_parameters Datatypes.S P) (shift_term r) (Succ (shift_term n)) Zero (lifted (Var 0)) (shift_term s) (shift_term v)))).
Lemma certificate_bounded P r n E v s : bounded (certificate P r n E v s).
Proof. apply bounded_ex,bounded_and;[apply fact_bounded|apply bounded_and;[apply rooted_bounded|apply replace_witness_bounded]]. Qed.
Lemma certificate_rename P r n E v s f : rename_formula f (certificate P r n E v s)=certificate (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f v) (rename_term f s).
Proof.
 unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ArithmeticIteratedEnvironmentSyntax.envshift_rename,rooted_rename,replace_witness_rename;
 rewrite lift_parameters_rename,parameters_shift,!rename_shift,!lifted_rename;cbn [rename_term lift_rename];rewrite ?rename_shift;reflexivity.
Qed.
Definition introduce G P r n E v s X
 (HX:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (lifts P) E X))
 (HR:derives G (rooted P n (lifted X)))
 (HV:derives G (replace_witness P r (Succ n) Zero (lifted X) s v)) : derives G (certificate P r n E v s).
Proof.
 apply (ex_intro _ _ X);cbn [inst subst_formula subst_term replace_zero];
 rewrite ArithmeticIteratedEnvironmentSyntax.envshift_subst,rooted_subst,replace_witness_subst,lift_parameters_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term,lifted_subst.
 apply and_intro;[apply reflects;exact (field_bound G _ _ (slot EnvShift) [E;X] 1 HX)|apply and_intro;[exact HX|apply and_intro;assumption]].
Defined.
Definition from_next G P r n E t v s d h l R
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (NE:derives G (source_environment P n E))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (shifted P Zero t s))
 (BD:derives G (Le (Succ d) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))))
 (HD:derives G (Le d n)) (HS:derives G (ArithmeticIteratedEnvironmentSyntax.source_scoped (lifts P) h l R))
 (HN:derives G (ArithmeticIteratedEnvironmentNext.next (lifts P) d h l R E)) : derives G (certificate P r n E v s).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite fact_rename in PHF.
 pose proof (renaming _ _ Datatypes.S NE) as PNE;rewrite source_environment_rename in PNE.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula rename_term] in PBS.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite shifted_rename in PHI.
 pose proof (renaming _ _ Datatypes.S BD) as PBD;cbn [rename_formula rename_term] in PBD.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;cbn [rename_formula rename_term] in PHD.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticIteratedEnvironmentSyntax.source_scoped_rename in PHS.
 eapply ex_elim;[exact HN|].
 unfold shift_formula;rewrite certificate_rename.
 match goal with |-derives ?C _=>assert (HR:derives C (rooted (rename_parameters Datatypes.S P) (shift_term n) (lifted (Var 0)))) end.
 { eapply ArithmeticWorkerEnvironmentState.introduce;
   [apply under;exact PBD|apply successor_monotone;apply under;exact PHD|apply under;exact PHS|eapply and_left;eapply and_right;apply here]. }
 eapply introduce;[eapply and_left;eapply and_right;eapply and_right;apply here|exact HR|].
 eapply with_shift;[apply under;exact PHM|apply under;exact PHF|apply under;exact PNE|eapply and_left;eapply and_right;eapply and_right;apply here|exact HR|apply under;exact PBS|apply under;exact PHI].
Defined.
Definition construct G P r n E t v s d h l R
 (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (NE:derives G (source_environment P n E))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (shifted P Zero t s))
 (HD:derives G (Le d n))
 (HS:derives G (ArithmeticIteratedEnvironmentSyntax.source_scoped (lifts P) h l R))
 (HR:derives G (ArithmeticIteratedEnvironmentSyntax.represented (lifts P) d R E)) : derives G (certificate P r n E v s).
Proof.
 assert (BD:derives G (Le (Succ d) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)))).
 { eapply transitive;[apply successor_monotone;exact HD|].
   eapply transitive;[apply successor_monotone;exact (ArithmeticWorkerConstructionOperations.source_field G P Replace _ 1 HF)|].
   apply forget_successor;exact (lift_depth_cover G P HM). }
 eapply from_next;[exact HM|exact HF|exact NE|exact BS|exact HI|exact BD|exact HD|exact HS|].
 exact (ArithmeticIteratedEnvironmentNext.construct_next G (lifts P) d h l R E (lift_conditions G P HM) BD HS HR).
Defined.
End ArithmeticWorkerConstructionLift.
Print Assumptions ArithmeticWorkerConstructionLift.with_shift.
Print Assumptions ArithmeticWorkerConstructionLift.construct.
