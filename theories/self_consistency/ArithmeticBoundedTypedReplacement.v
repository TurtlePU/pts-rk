(** The bounded worker's actual replacement output receives typing from
    a fixed origin derivation. Direct offsets, one-step shifts and worker
    identity are retained; the output typing is constructed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup
 ArithmeticLiftedEnvironmentSyntax ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax
 ArithmeticBoundedWorkerLift ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetContextData.
Module ArithmeticBoundedTypedReplacement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax
 ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax.
Definition cover P Q:=Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))
 (ArithmeticOffsetSubstitutionSetup.raw_source_bound (ArithmeticTypingOffsetParameters.substitutions Q)).
Lemma cover_rename P Q f : rename_formula f (cover P Q)=
 cover (rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q).
Proof. reflexivity. Qed.
Definition export_shift G P Q k t u (HM:derives G (conditions P))
 (HQ:derives G (ArithmeticTypingOffsetSetup.conditions Q)) (HC:derives G (cover P Q))
 (HS:derives G (shifted P k t u)) : derives G (ArithmeticTypingOffsetOrigin.shifted Q k t u).
Proof. eapply ArithmeticModelCarrier.original_fact;
 [exact HC|exact (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HM))|
  exact (ArithmeticOffsetSubstitutionSetup.raw_source_model G (ArithmeticTypingOffsetParameters.substitutions Q)
    (ArithmeticTypingOffsetModels.substitution_conditions G Q HQ))|exact HS]. Defined.
Definition next_depth G Q m n d (HA:derives G (Eq (ArithmeticTypingOffsetParameters.amount Q) (Succ d)))
 (HN:derives G (Eq n (Add m d))) : derives G (Eq (Add m (ArithmeticTypingOffsetParameters.amount Q)) (Succ n)).
Proof. eapply ArithmeticEquality.transitivity;[apply addition_right;exact HA|].
 eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor,symmetry;exact HN]. Defined.
Definition point P Q r n E s F t A u v w:=And
 (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;n;E;s;w])
 (And (shifted P Zero v w) (ArithmeticTypingOffsetOrigin.value Q n F Zero t A u w)).
Definition result P Q r n E s F t A u v:=BEx (range_bound P)
 (point (rename_parameters Datatypes.S P) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
  (shift_term r) (shift_term n) (shift_term E) (shift_term s) (shift_term F)
  (shift_term t) (shift_term A) (shift_term u) (shift_term v) (Var 0)).
Lemma point_bounded P Q r n E s F t A u v w : bounded (point P Q r n E s F t A u v w).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|apply ArithmeticTypingOffsetOrigin.value_bounded]]. Qed.
Lemma result_bounded P Q r n E s F t A u v : bounded (result P Q r n E s F t A u v).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P Q r n E s F t A u v w f : rename_formula f (point P Q r n E s F t A u v w)=
 point (rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f s) (rename_term f F)
 (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f v) (rename_term f w).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,shifted_rename,ArithmeticTypingOffsetOrigin.value_rename;reflexivity. Qed.
Lemma point_subst P Q r n E s F t A u v w f : subst_formula f (point P Q r n E s F t A u v w)=
 point (subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q)
 (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f s) (subst_term f F)
 (subst_term f t) (subst_term f A) (subst_term f u) (subst_term f v) (subst_term f w).
Proof. unfold point;cbn [subst_formula];rewrite fact_subst,shifted_subst,ArithmeticTypingOffsetOrigin.value_subst;reflexivity. Qed.
Lemma result_rename P Q r n E s F t A u v f : rename_formula f (result P Q r n E s F t A u v)=
 result (rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f s) (rename_term f F)
 (rename_term f t) (rename_term f A) (rename_term f u) (rename_term f v).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_rename,parameters_shift,
 ArithmeticTypingOffsetParameters.parameters_shift,!rename_shift;reflexivity. Qed.
Definition introduce G P Q r n E s F t A u v w (BW:derives G (Le w (range_bound P)))
 (HW:derives G (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;n;E;s;w]))
 (HS:derives G (shifted P Zero v w))
 (HT:derives G (ArithmeticTypingOffsetOrigin.value Q n F Zero t A u w)) : derives G (result P Q r n E s F t A u v).
Proof.
 apply (ex_intro _ _ w);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst,
 ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[exact BW|apply and_intro;[exact HW|apply and_intro;assumption]].
Defined.
Definition typed_value G P Q m D t A n d u v F z w
 (HM:derives G (conditions P)) (HQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (HC:derives G (cover P Q))
 (HA:derives G (Eq (ArithmeticTypingOffsetParameters.amount Q) (Succ d)))
 (HN:derives G (Eq n (Add m d)))
 (HT:derives G (ArithmeticTypingOffsetOrigin.origin Q m D t A))
 (SA:derives G (ArithmeticTypingOffsetOrigin.type_scope Q m A))
 (HU:derives G (ArithmeticTypingOffsetOrigin.offset Q Zero d t u))
 (HV:derives G (ArithmeticTypingOffsetOrigin.offset Q Zero d A v))
 (HD:derives G (ArithmeticOffsetContextData.insertion (ArithmeticTypingOffsetParameters.insert_table Q)
  (Succ (ArithmeticTypingOffsetParameters.context_bound Q)) m D Zero F))
 (HZ:derives G (shifted P Zero u z)) (HW:derives G (shifted P Zero v w)) :
 derives G (ArithmeticTypingOffsetOrigin.value Q (Succ n) F Zero t A z w).
Proof.
 eapply ArithmeticTypingOffsetOrigin.value_depth;[exact (next_depth G Q m n d HA HN)|].
 exact (ArithmeticTypingOffsetOrigin.preserve G Q m D t A Zero d u v F z w HQ HA (zero G m)
  HT SA HU HV (export_shift G P Q Zero u z HM HQ HC HZ) (export_shift G P Q Zero v w HM HQ HC HW) HD).
Defined.
Definition typed_result G P Q r m D t A n d u v E s F z
 (HM:derives G (conditions P)) (HQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (HC:derives G (cover P Q))
 (HA:derives G (Eq (ArithmeticTypingOffsetParameters.amount Q) (Succ d)))
 (HN:derives G (Eq n (Add m d)))
 (HT:derives G (ArithmeticTypingOffsetOrigin.origin Q m D t A))
 (SA:derives G (ArithmeticTypingOffsetOrigin.type_scope Q m A))
 (HU:derives G (ArithmeticTypingOffsetOrigin.offset Q Zero d t u))
 (HV:derives G (ArithmeticTypingOffsetOrigin.offset Q Zero d A v))
 (HD:derives G (ArithmeticOffsetContextData.insertion (ArithmeticTypingOffsetParameters.insert_table Q)
  (Succ (ArithmeticTypingOffsetParameters.context_bound Q)) m D Zero F))
 (HZ:derives G (shifted P Zero u z))
 (HW:derives G (replace_witness P r (Succ n) Zero E s v)) :
 derives G (result P Q r (Succ n) E s F t A z v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite cover_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;cbn [rename_formula rename_term] in PHA.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;cbn [rename_formula rename_term] in PHN.
 pose proof (renaming _ _ Datatypes.S HT) as PHT;rewrite ArithmeticTypingOffsetOrigin.origin_rename in PHT.
 pose proof (renaming _ _ Datatypes.S SA) as PSA;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in PSA.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite ArithmeticTypingOffsetOrigin.offset_rename in PHU.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite ArithmeticTypingOffsetOrigin.offset_rename in PHV.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite ArithmeticOffsetContextData.insertion_rename in PHD.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;rewrite shifted_rename in PHZ.
 eapply ex_elim;[exact HW|].
 unfold shift_formula;rewrite result_rename.
 eapply introduce;[eapply and_left;apply here|eapply and_left;eapply and_right;apply here|
  do 2 eapply and_right;apply here|].
 eapply typed_value;
 [apply under;exact PHM|apply under;exact PHQ|apply under;exact PHC|apply under;exact PHA|
  apply under;exact PHN|apply under;exact PHT|apply under;exact PSA|apply under;exact PHU|
  apply under;exact PHV|apply under;exact PHD|apply under;exact PHZ|do 2 eapply and_right;apply here].
Defined.
Definition lift_entry G P Q r m D t A n d u v E a X s F z
 (HM:derives G (conditions P)) (HQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (HC:derives G (cover P Q))
 (HA:derives G (Eq (ArithmeticTypingOffsetParameters.amount Q) (Succ d)))
 (HN:derives G (Eq n (Add m d)))
 (HT:derives G (ArithmeticTypingOffsetOrigin.origin Q m D t A))
 (SA:derives G (ArithmeticTypingOffsetOrigin.type_scope Q m A))
 (HU:derives G (ArithmeticTypingOffsetOrigin.offset Q Zero d t u))
 (HV:derives G (ArithmeticTypingOffsetOrigin.offset Q Zero d A v))
 (HD:derives G (ArithmeticOffsetContextData.insertion (ArithmeticTypingOffsetParameters.insert_table Q)
  (Succ (ArithmeticTypingOffsetParameters.context_bound Q)) m D Zero F))
 (HZ:derives G (shifted P Zero u z))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;a;v]))
 (NE:derives G (source_environment P n E))
 (HX:derives G (ArithmeticBoundedWorkerLift.envshift P E X))
 (HR:derives G (rooted P n E (lifted X)))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (shifted P Zero a s)) :
 derives G (result P Q r (Succ n) (lifted X) s F t A z v).
Proof. eapply typed_result;[exact HM|exact HQ|exact HC|exact HA|exact HN|exact HT|exact SA|
 exact HU|exact HV|exact HD|exact HZ|].
 exact (ArithmeticBoundedWorkerLift.with_shift G P r n E a v X s HM HF NE HX HR BS HI).
Defined.
End ArithmeticBoundedTypedReplacement.
Print Assumptions ArithmeticBoundedTypedReplacement.typed_value.
Print Assumptions ArithmeticBoundedTypedReplacement.typed_result.
Print Assumptions ArithmeticBoundedTypedReplacement.lift_entry.
