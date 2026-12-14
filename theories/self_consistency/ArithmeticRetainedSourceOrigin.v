(** Retain the original environment observer as well as the literal offsets.
    Both typing and normality stay in that fixed observer under binders.
    The certificate bound does not grow with the target prefix model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations
 ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetTypeScope ArithmeticFixedOriginSyntax ArithmeticFixedOriginOperations
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftExtension.
Module ArithmeticRetainedSourceOrigin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ren:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation sub:=ArithmeticHereditaryNormalSetup.subst_parameters.
Local Abbreviation pup:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation oup:=ArithmeticHereditaryNormalSetup.up_parameters.
Local Abbreviation nb:=ArithmeticHereditaryNormalSetup.normal_bound.
Definition point O P m D d u t A:=And (ArithmeticTypingOffsetOrigin.origin P m D t A)
 (And (typed O m D t A) (And (normal O m t) (ArithmeticTypingOffsetOrigin.offset P Zero d t u))).
Definition entry O P m D d u:=exists_block 2 (nb O)
 (point (oup 2 O) (pup 2 P) (up 2 m) (up 2 D) (up 2 d) (up 2 u) (Var 1) (Var 0)).
Lemma point_bounded O P m D d u t A:bounded (point O P m D d u t A).
Proof. unfold point;apply bounded_and;[apply fact_bounded|apply bounded_and;
 [apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply bounded_and;
 [apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply fact_bounded]]]. Qed.
Lemma entry_bounded O P m D d u:bounded (entry O P m D d u).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_ren O P m D d u t A f:rename_formula f (point O P m D d u t A)=
 point (ren f O) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (rename_term f m) (rename_term f D) (rename_term f d) (rename_term f u) (rename_term f t) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticTypingOffsetOrigin.origin_rename,
 ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Lemma point_sub O P m D d u t A f:subst_formula f (point O P m D d u t A)=
 point (sub f O) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (subst_term f m) (subst_term f D) (subst_term f d) (subst_term f u) (subst_term f t) (subst_term f A).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticFixedOriginSyntax.origin_subst,
 ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypingOffsetOrigin.offset_subst;reflexivity. Qed.
Lemma entry_ren O P m D d u f:rename_formula f (entry O P m D d u)=
 entry (ren f O) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (rename_term f m) (rename_term f D) (rename_term f d) (rename_term f u).
Proof. unfold entry;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,
 ArithmeticHereditaryNormalSetup.up_parameters_rename,ArithmeticTypingOffsetParameters.up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma entry_sub O P m D d u f:subst_formula f (entry O P m D d u)=
 entry (sub f O) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (subst_term f m) (subst_term f D) (subst_term f d) (subst_term f u).
Proof. unfold entry;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,
 ArithmeticHereditaryNormalSetup.up_parameters_subst,ArithmeticTypingOffsetParameters.up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition introduce G O P m D d u t A (H:derives G (point O P m D d u t A)):
 derives G (entry O P m D d u).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ H)) as ty.
 unfold entry;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>A|_=>t end)).
 - intros [|[|i]] hi;try lia;apply reflects;
   [exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [m;D;t;A] 3 ty)|
    exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [m;D;t;A] 2 ty)].
 - rewrite point_sub,ArithmeticHereditaryNormalSetup.parameters_assign,
   ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up;exact H.
Defined.
Definition initial G O P m D t A
 (MO:derives G (ArithmeticHereditaryNormalSetup.conditions O))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (BS:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound O) (ArithmeticTypingOffsetParameters.src_bound P)))
 (BN:derives G (Le (nb O) (ArithmeticTypingOffsetParameters.src_bound P)))
 (TY:derives G (typed O m D t A)) (NF:derives G (normal O m t)):
 derives G (entry O P m D Zero t).
Proof.
 assert (old:derives G (ArithmeticTypingOffsetOrigin.origin P m D t A)).
 { eapply ArithmeticRelativeModelCarrier.two_model_fact;[exact BN|exact BS|
   exact (ArithmeticHereditaryNormalSetup.original_model G O MO)|exact (ArithmeticTypingOffsetSetup.source_original G P MP)|
   exact (ArithmeticHereditaryNormalSetup.normal_model G O MO)|exact (ArithmeticTypingOffsetSetup.source_auxiliary G P MP)|exact TY]. }
 apply (introduce G O P m D Zero t t A);apply and_intro;[exact old|].
 apply and_intro;[exact TY|apply and_intro;[exact NF|]].
 exact (ArithmeticFixedOriginOperations.zero_offset G P m t MP (ArithmeticFixedOriginOperations.subject_scope G P m D t A MP old)).
Defined.
Definition advance_point G O P m D d u t A v
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions P))))
 (H:derives G (point O P m D d u t A))
 (HU:derives G (ArithmeticTypingOffsetOrigin.shifted P Zero u v)):
 derives G (point O P m D (Succ d) v t A).
Proof.
 pose proof (and_left _ _ _ H) as old.
 apply and_intro;[exact old|apply and_intro;[eapply and_left;eapply and_right;exact H|]].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact H|].
 eapply ArithmeticOffsetShiftExtension.advance;
 [exact (ArithmeticTypingOffsetModels.substitution_conditions G P MP)|exact HD|apply zero|
 exact (ArithmeticFixedOriginOperations.subject_scope G P m D t A MP old)|do 3 eapply and_right;exact H|exact HU].
Defined.
Definition advance G O P m D d u v
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions P))))
 (H:derives G (entry O P m D d u))
 (HU:derives G (ArithmeticTypingOffsetOrigin.shifted P Zero u v)):
 derives G (entry O P m D (Succ d) v).
Proof.
 pose proof (push 2 (nb O) G _ MP) as mp;unfold raise in mp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mp.
 pose proof (push 2 (nb O) G _ HD) as hd.
 pose proof (push 2 (nb O) G _ HU) as hu;unfold raise in hu;rewrite ArithmeticTypingOffsetOrigin.shifted_rename in hu.
 unfold entry in *;eapply ArithmeticBoundedBlockMapping.map_block;[|exact H].
 eapply advance_point;[apply under;exact mp|apply under;exact hd|apply here|apply under;exact hu].
Defined.
Definition initial_value G S O P r k C n D E i A u V
 (MO:derives G (ArithmeticHereditaryNormalSetup.conditions O))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (BS:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound O) (ArithmeticTypingOffsetParameters.src_bound P)))
 (BN:derives G (Le (nb O) (ArithmeticTypingOffsetParameters.src_bound P)))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment O n E))
 (row:derives G (ArithmeticJointEnvironment.value S O O r k C n D E i A u V)):
 derives G (entry O P n D Zero u).
Proof.
 eapply initial;[exact MO|exact MP|exact BS|exact BN|eapply and_left;do 2 eapply and_right;exact row|].
 eapply ArithmeticHereditaryNormalOperations.lookup_normal;[exact MO|exact NE|eapply and_left;exact row].
Defined.
End ArithmeticRetainedSourceOrigin.
Print Assumptions ArithmeticRetainedSourceOrigin.entry_bounded.
Print Assumptions ArithmeticRetainedSourceOrigin.advance.
Print Assumptions ArithmeticRetainedSourceOrigin.initial_value.
