(** A lifted environment entry retains BOTH its computed replacement type
    and typing. The replacement result is constructed, then the proved typing
    insertion theorem consumes its actual output Shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticModelCarrier ArithmeticContextInsertionSyntax ArithmeticTypingShiftSetup ArithmeticTypingShiftResults ArithmeticTypingShift ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionLift ArithmeticWorkerTransportSyntax.
Module ArithmeticTypedReplacementLift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition typing Q n D u V:=fact (ArithmeticTypingShiftSetup.src_aux Q)
 (Succ (ArithmeticTypingShiftSetup.src_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;u;V].
Definition output_typing Q n D u V:=fact (ArithmeticTypingShiftSetup.out_aux Q)
 (Succ (ArithmeticTypingShiftSetup.out_aux_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;u;V].
Definition insertion Q n D E:=ArithmeticContextInsertionSyntax.insertion
 (ArithmeticTypingShiftSetup.insert_table Q) (Succ (ArithmeticTypingShiftSetup.context_bound Q)) n D Zero E.
Definition cover P Q:=Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticTypingShiftSetup.shift_bound Q).
Lemma typing_rename Q n D u V f : rename_formula f (typing Q n D u V)=typing (ArithmeticTypingShiftSetup.rename_parameters f Q) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V).
Proof. unfold typing;rewrite fact_rename;reflexivity. Qed.
Lemma output_typing_rename Q n D u V f : rename_formula f (output_typing Q n D u V)=output_typing (ArithmeticTypingShiftSetup.rename_parameters f Q) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V).
Proof. unfold output_typing;rewrite fact_rename;reflexivity. Qed.
Lemma output_typing_subst Q n D u V f : subst_formula f (output_typing Q n D u V)=output_typing (ArithmeticTypingShiftSetup.subst_parameters f Q) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V).
Proof. unfold output_typing;rewrite fact_subst;reflexivity. Qed.
Lemma insertion_rename Q n D E f : rename_formula f (insertion Q n D E)=insertion (ArithmeticTypingShiftSetup.rename_parameters f Q) (rename_term f n) (rename_term f D) (rename_term f E).
Proof. unfold insertion;rewrite ArithmeticContextInsertionSyntax.insertion_rename;reflexivity. Qed.
Lemma cover_rename P Q f : rename_formula f (cover P Q)=cover (rename_parameters f P) (ArithmeticTypingShiftSetup.rename_parameters f Q).
Proof. reflexivity. Qed.
Definition export_shift G P Q k t u (HM:derives G (conditions P))
 (HQ:derives G (ArithmeticTypingShiftSetup.conditions Q)) (HC:derives G (cover P Q))
 (HS:derives G (shifted P k t u)) : derives G
 (fact (ArithmeticTypingShiftSetup.shift_table Q) (Succ (ArithmeticTypingShiftSetup.shift_bound Q)) Shift [k;t;u]).
Proof. eapply ArithmeticModelCarrier.original_fact;
 [exact HC|exact (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HM))|
  exact (ArithmeticTypingShiftSetup.shift_original G Q HQ)|exact HS]. Defined.
Definition point P Q r n F s D u v w:=And
 (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;n;F;s;w])
 (And (shifted P Zero v w) (output_typing Q n D u w)).
Definition result P Q r n F s D u v:=BEx (range_bound P)
 (point (rename_parameters Datatypes.S P) (ArithmeticTypingShiftSetup.rename_parameters Datatypes.S Q)
  (shift_term r) (shift_term n) (shift_term F) (shift_term s) (shift_term D) (shift_term u) (shift_term v) (Var 0)).
Lemma point_bounded P Q r n F s D u v w : bounded (point P Q r n F s D u v w).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_and;[apply shifted_bounded|apply fact_bounded]]. Qed.
Lemma result_bounded P Q r n F s D u v : bounded (result P Q r n F s D u v).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P Q r n F s D u v w f : rename_formula f (point P Q r n F s D u v w)=point
 (rename_parameters f P) (ArithmeticTypingShiftSetup.rename_parameters f Q) (rename_term f r) (rename_term f n) (rename_term f F) (rename_term f s) (rename_term f D) (rename_term f u) (rename_term f v) (rename_term f w).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,shifted_rename,output_typing_rename;reflexivity. Qed.
Lemma point_subst P Q r n F s D u v w f : subst_formula f (point P Q r n F s D u v w)=point
 (subst_parameters f P) (ArithmeticTypingShiftSetup.subst_parameters f Q) (subst_term f r) (subst_term f n) (subst_term f F) (subst_term f s) (subst_term f D) (subst_term f u) (subst_term f v) (subst_term f w).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,shifted_subst,output_typing_subst;reflexivity. Qed.
Lemma result_rename P Q r n F s D u v f : rename_formula f (result P Q r n F s D u v)=result
 (rename_parameters f P) (ArithmeticTypingShiftSetup.rename_parameters f Q) (rename_term f r) (rename_term f n) (rename_term f F) (rename_term f s) (rename_term f D) (rename_term f u) (rename_term f v).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_rename,parameters_shift,ArithmeticTypingShiftSetup.parameters_shift,!rename_shift;reflexivity. Qed.
Definition introduce G P Q r n F s D u v w (BW:derives G (Le w (range_bound P)))
 (HW:derives G (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;n;F;s;w]))
 (HS:derives G (shifted P Zero v w)) (HT:derives G (output_typing Q n D u w)) : derives G (result P Q r n F s D u v).
Proof.
 apply (ex_intro _ _ w);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst,ArithmeticTypingShiftSetup.parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[exact BW|apply and_intro;[exact HW|apply and_intro;assumption]].
Defined.
Definition typed_result G P Q r n F s D u E z v
 (HM:derives G (conditions P)) (HQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (HC:derives G (cover P Q)) (HT:derives G (typing Q n D u v))
 (HD:derives G (insertion Q n D E)) (HU:derives G (shifted P Zero u z))
 (HW:derives G (replace_witness P r (Succ n) Zero F s v)) : derives G (result P Q r (Succ n) F s E z v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticTypingShiftSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite cover_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HT) as PHT;rewrite typing_rename in PHT.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite insertion_rename in PHD.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite shifted_rename in PHU.
 eapply ex_elim;[exact HW|].
 unfold shift_formula;rewrite result_rename.
 eapply introduce;[eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|].
 eapply and_right;eapply ArithmeticTypingShift.typing_transport;
 [apply under;exact PHQ|apply under;exact PHT|apply under;exact PHD|
  eapply export_shift;[apply under;exact PHM|apply under;exact PHQ|apply under;exact PHC|apply under;exact PHU]|
  eapply export_shift;[apply under;exact PHM|apply under;exact PHQ|apply under;exact PHC|eapply and_right;eapply and_right;apply here]].
Defined.
Definition lift_entry G P Q r n E t v X s D u F z
 (HM:derives G (conditions P)) (HQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (HC:derives G (cover P Q))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;v]))
 (NE:derives G (source_environment P n E))
 (HX:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (lifts P) E X))
 (HR:derives G (rooted P n (lifted X)))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (shifted P Zero t s))
 (HT:derives G (typing Q n D u v)) (HD:derives G (insertion Q n D F))
 (HU:derives G (shifted P Zero u z)) : derives G (result P Q r (Succ n) (lifted X) s F z v).
Proof. eapply typed_result;[exact HM|exact HQ|exact HC|exact HT|exact HD|exact HU|].
 exact (ArithmeticWorkerConstructionLift.with_shift G P r n E t v X s HM HF NE HX HR BS HI).
Defined.
End ArithmeticTypedReplacementLift.
Print Assumptions ArithmeticTypedReplacementLift.typed_result.
Print Assumptions ArithmeticTypedReplacementLift.lift_entry.
