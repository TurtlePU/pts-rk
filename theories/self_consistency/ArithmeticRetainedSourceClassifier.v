(** Recover the changing classifier from the remembered subject origin.
    Construct its actual offset, transport the original typing, and compare
    with the current typing. No classifier history is stored under binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNormalizedProgram
 ArithmeticTypingFunctionality ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetTypeScope ArithmeticTypingOffsetOperations
 ArithmeticTypingOffsetResults ArithmeticTypingOffset ArithmeticOffsetContextData
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftTotality
 ArithmeticOffsetShiftOutputSyntax ArithmeticRetainedLambdaOrigin ArithmeticRetainedSourceOrigin
 ArithmeticTypingOffsetReamount ArithmeticTypedOffsetPrefix ArithmeticFixedOriginInterpretation.
Module ArithmeticRetainedSourceClassifier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin.ArithmeticTypingOffsetOrigin.
Local Abbreviation current P m E u V:=(fact (out_aux P) (Succ (out_aux_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add m (amount P);E;u;V]).
Definition total G P m D t A (HP:derives G (conditions P)) (HT:derives G (origin P m D t A)):
 derives G (ArithmeticOffsetShiftOutputSyntax.certificate (offset_bound P) (offset_table P) (amount P) m Zero A).
Proof.
 pose proof (substitution_conditions G P HP) as MS.
 pose proof (coherence_conditions G P HP) as MC.
 eapply ArithmeticOffsetShiftTotality.shift_total;
 [exact (input_original G P HP)|exact (ArithmeticOffsetShiftCoherenceSetup.original_model G _ MC)|
  exact (ArithmeticOffsetShiftCoherenceSetup.offset_model G _ MC)|
  exact (ArithmeticOffsetSubstitutionSetup.offset_capacity G _ MS)|exact (amount_input_bound G P HP)|
  apply zero|exact (ArithmeticTypingOffsetTypeScope.derive G P m D t A HP HT)].
Defined.
Definition unique G P m D E u V t A C (HP:derives G (conditions P))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) m D Zero E))
 (HT:derives G (origin P m D t A)) (HU:derives G (offset P Zero (amount P) t u))
 (HC:derives G (offset P Zero (amount P) A C)) (HV:derives G (current P m E u V)):
 derives G (offset P Zero (amount P) A V).
Proof.
 pose proof (ArithmeticTypingOffset.typing_transport G P m D t A Zero E u C HP HT HI HU HC) as typed.
 assert (same:derives G (Eq C V)).
 { eapply ArithmeticTypingFunctionality.type_unique;
   [exact (target_original G P HP)|exact (target_auxiliary G P HP)|exact (and_right _ _ _ typed)|exact HV]. }
 eapply ArithmeticFactTransport.transport;[|exact HC].
 do 3 (split;[apply eq_reflexivity|]);split;[exact same|exact tt].
Defined.
Definition classifier G P m D E u V t A (HP:derives G (conditions P))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) m D Zero E))
 (HT:derives G (origin P m D t A)) (HU:derives G (offset P Zero (amount P) t u))
 (HV:derives G (current P m E u V)):
 derives G (offset P Zero (amount P) A V).
Proof.
 pose proof (renaming _ _ Datatypes.S HP) as hp;rewrite conditions_rename in hp.
 pose proof (renaming _ _ Datatypes.S HI) as hi;rewrite ArithmeticOffsetContextData.insertion_rename in hi.
 pose proof (renaming _ _ Datatypes.S HT) as ht;rewrite origin_rename in ht.
 pose proof (renaming _ _ Datatypes.S HU) as hu;rewrite offset_rename in hu.
 pose proof (renaming _ _ Datatypes.S HV) as hv;rewrite fact_rename in hv.
 pose proof (total G P m D t A HP HT) as exists_offset.
 unfold ArithmeticOffsetShiftOutputSyntax.certificate in exists_offset.
 eapply ex_elim;[exact exists_offset|].
 unfold shift_formula;rewrite offset_rename.
 eapply (unique _ (rename_parameters Datatypes.S P) (shift_term m) (shift_term D) (shift_term E)
  (shift_term u) (shift_term V) (shift_term t) (shift_term A) (Var 0));
 [relax hp|relax hi|relax ht|relax hu|do 2 eapply and_right;apply here|relax hv].
Defined.
Definition point O P m D u V t A:=And (ArithmeticRetainedSourceOrigin.point O P m D (amount P) u t A)
 (And (ArithmeticTypedEnvironmentSyntax.lambda t) (offset P Zero (amount P) A V)).
Definition entry O P m D u V:=exists_block 2 (ArithmeticHereditaryNormalSetup.normal_bound O)
 (point (ArithmeticHereditaryNormalSetup.up_parameters 2 O) (up_parameters 2 P)
  (up 2 m) (up 2 D) (up 2 u) (up 2 V) (Var 1) (Var 0)).
Lemma point_ren O P m D u V t A f:rename_formula f (point O P m D u V t A)=
 point (ArithmeticHereditaryNormalSetup.rename_parameters f O) (rename_parameters f P)
 (rename_term f m) (rename_term f D) (rename_term f u) (rename_term f V) (rename_term f t) (rename_term f A).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticRetainedSourceOrigin.point_ren,
 ArithmeticTypedEnvironmentSyntax.lambda_rename,offset_rename;reflexivity. Qed.
Lemma entry_ren O P m D u V f:rename_formula f (entry O P m D u V)=
 entry (ArithmeticHereditaryNormalSetup.rename_parameters f O) (rename_parameters f P)
 (rename_term f m) (rename_term f D) (rename_term f u) (rename_term f V).
Proof. unfold entry;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,
 ArithmeticHereditaryNormalSetup.up_parameters_rename,up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma entry_bounded O P m D u V:bounded (entry O P m D u V).
Proof. apply exists_bounded,bounded_and;[apply ArithmeticRetainedSourceOrigin.point_bounded|
 apply bounded_and;[apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply fact_bounded]]. Qed.
Definition recover_point G O P m D E u V t A (HP:derives G (conditions P))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) m D Zero E))
 (H:derives G (ArithmeticRetainedSourceOrigin.point O P m D (amount P) u t A))
 (HV:derives G (current P m E u V)) (HL:derives G (ArithmeticTypedEnvironmentSyntax.lambda u)):
 derives G (point O P m D u V t A).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as subject.
 apply and_intro;[exact H|apply and_intro].
 - eapply ArithmeticRetainedLambdaOrigin.reflect;
   [exact (ArithmeticTypingOffsetOperations.offset_model G P HP)|exact subject|exact HL].
 - eapply classifier;[exact HP|exact HI|exact (and_left _ _ _ H)|exact subject|exact HV].
Defined.
Definition recover G O P m D E u V (HP:derives G (conditions P))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) m D Zero E))
 (H:derives G (ArithmeticRetainedSourceOrigin.entry O P m D (amount P) u))
 (HV:derives G (current P m E u V)) (HL:derives G (ArithmeticTypedEnvironmentSyntax.lambda u)):
 derives G (entry O P m D u V).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.normal_bound O) G _ HP) as hp;unfold raise in hp;rewrite conditions_rename in hp.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.normal_bound O) G _ HI) as hi;unfold raise in hi;rewrite ArithmeticOffsetContextData.insertion_rename in hi.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.normal_bound O) G _ HV) as hv;unfold raise in hv;rewrite fact_rename in hv.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.normal_bound O) G _ HL) as hl;unfold raise in hl;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in hl.
 unfold entry,ArithmeticRetainedSourceOrigin.entry;eapply ArithmeticBoundedBlockMapping.map_block;[|exact H].
 eapply recover_point;[relax hp|relax hi|apply here|relax hv|relax hl].
Defined.
Definition at_depth O P m D d u V:=entry O (ArithmeticTypingOffsetReamount.at_amount P d Zero) m D u V.
Lemma at_depth_ren O P m D d u V f:rename_formula f (at_depth O P m D d u V)=
 at_depth (ArithmeticHereditaryNormalSetup.rename_parameters f O) (rename_parameters f P)
 (rename_term f m) (rename_term f D) (rename_term f d) (rename_term f u) (rename_term f V).
Proof. unfold at_depth;rewrite entry_ren,ArithmeticTypingOffsetReamount.at_amount_rename;reflexivity. Qed.
Definition with_prefix G O P m D d E u V (HP:derives G (conditions P))
 (HA:derives G (Le d (amount P)))
 (SC:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [m;D]))
 (HS:derives G (ArithmeticTypedOffsetPrefix.state P m D d E))
 (HB:derives G (Le E (ArithmeticFixedOriginInterpretation.seed P)))
 (HE:derives G (ArithmeticRetainedSourceOrigin.entry O P m D d u))
 (HV:derives G (fact (out_aux P) (Succ (out_aux_bound P))
  (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Add m d;E;u;V]))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lambda u)):
 derives G (at_depth O P m D d u V).
Proof.
 pose proof (renaming _ _ Datatypes.S SC) as sc;rewrite fact_rename in sc.
 pose proof (renaming _ _ Datatypes.S HS) as hs;rewrite ArithmeticTypedOffsetPrefix.state_rename in hs.
 pose proof (renaming _ _ Datatypes.S HB) as hb.
 pose proof (renaming _ _ Datatypes.S HE) as he;rewrite ArithmeticRetainedSourceOrigin.entry_ren in he.
 pose proof (renaming _ _ Datatypes.S HV) as hv;rewrite fact_rename in hv.
 pose proof (renaming _ _ Datatypes.S HL) as hl;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in hl.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct G P d HP HA)|].
 unfold shift_formula;rewrite at_depth_ren.
 eapply (recover _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S O)
  (ArithmeticTypingOffsetReamount.at_amount (rename_parameters Datatypes.S P) (shift_term d) (Var 0))
  (shift_term m) (shift_term D) (shift_term E) (shift_term u) (shift_term V)).
 - eapply and_right;apply here.
 - eapply ArithmeticTypedOffsetPrefix.realize;[eapply and_right;apply here|relax sc|relax hs|relax hb].
 - relax he.
 - relax hv.
 - relax hl.
Defined.
End ArithmeticRetainedSourceClassifier.
Print Assumptions ArithmeticRetainedSourceClassifier.classifier.
Print Assumptions ArithmeticRetainedSourceClassifier.recover.
Print Assumptions ArithmeticRetainedSourceClassifier.with_prefix.
