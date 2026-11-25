(** Reindex an actual scoped environment at cutoff c by d declarations.
    Course-of-values induction follows its original EnvScope derivation.
    The result shares the offset construction's size envelope and includes
    the destination scope and the offset equation for every pair of lookups. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions
  ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula
  ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
  ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds
  ArithmeticOffsetEnvironmentSetup StructuralCodes ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
  ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScope
  ArithmeticOffsetEnvironmentConstructors ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetShiftOutputSyntax
  ArithmeticOffsetShiftTotality ArithmeticDomainDeductions ArithmeticBinaryConstructors ArithmeticCallBounds
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticFactTransport ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticShiftEnvelopes
  ArithmeticStrongInduction ArithmeticFusedCapturedReindexEntries ArithmeticFusedCapturedReindexWitness.
Module ArithmeticFusedCapturedReindex.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds
  ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup StructuralCodes
  ArithmeticOffsetEnvironmentSyntax.ArithmeticOffsetEnvironmentSyntax
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticStrongInduction.ArithmeticStrongInduction.
Module W:=ArithmeticFusedCapturedReindexWitness.ArithmeticFusedCapturedReindexWitness.
Module Construction.
Import W.
Lemma observer_ren P f:W.observer (W.rename_parameters f P)=ArithmeticOffsetEnvironmentSetup.rename_parameters f (W.observer P).
Proof. reflexivity. Qed.
Lemma observer_sub P f:W.observer (W.subst_parameters f P)=ArithmeticOffsetEnvironmentSetup.subst_parameters f (W.observer P).
Proof. reflexivity. Qed.

Definition certificate (P:W.parameters) c d n k E:=BEx (Exp (exponent P E))
 (And (envelope (exponent (rename_parameters Datatypes.S P) (shift_term E)) (Var 0))
 (And (W.mapped (rename_parameters Datatypes.S P) (shift_term c) (shift_term d) (shift_term E) (Var 0))
 (scoped (rename_parameters Datatypes.S P) (Add (shift_term n) (shift_term d)) (shift_term k) (Var 0)))).
Definition point (P:W.parameters) c d n k E:=Imp (Le c n) (Imp (source_scoped P n k E) (certificate P c d n k E)).
Definition at_code (P:W.parameters) c d E:=ArithmeticBoundedQuantifierBlocks.alls 2 (source_bound P)
 (point (up_parameters 2 P) (up 2 c) (up 2 d) (Var 1) (Var 0) (up 2 E)).
Definition property P c d:=at_code (rename_parameters Datatypes.S P) (shift_term c) (shift_term d) (Var 0).
Lemma certificate_bounded P c d n k E : bounded (certificate P c d n k E).
Proof. apply bounded_ex,bounded_and;[constructor|apply bounded_and;[apply W.mapped_bounded|apply fact_bounded]]. Qed.
Lemma certificate_rename P c d n k E f : rename_formula f (certificate P c d n k E)=
 certificate (rename_parameters f P) (rename_term f c) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E).
Proof.
 unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ?exponent_rename,?envelope_rename,?W.mapped_rename,?scoped_rename,?rename_shift;
 cbn [map rename_term lift_rename];rewrite ?exponent_rename,?rename_shift,?parameters_shift,?observer_ren,?ArithmeticOffsetEnvironmentSetup.parameters_shift;reflexivity.
Qed.
Lemma certificate_subst P c d n k E f : subst_formula f (certificate P c d n k E)=
 certificate (subst_parameters f P) (subst_term f c) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E).
Proof.
 unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ?exponent_subst,?ArithmeticNaturalTotality.envelope_subst,?W.mapped_subst,?scoped_subst,?lift_shift;
 cbn [map subst_term lift_subst];rewrite ?exponent_subst,?lift_shift,?parameters_lift,?observer_sub,?observer_ren,?ArithmeticOffsetEnvironmentSyntax.parameters_lift;reflexivity.
Qed.
Definition introduce G (P:W.parameters) c d n k E F (HE:derives G (envelope (exponent P E) F))
 (HM:derives G (W.mapped P c d E F)) (HS:derives G (scoped P (Add n d) k F)) : derives G (certificate P c d n k E).
Proof.
 apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero].
 rewrite ArithmeticNaturalTotality.envelope_subst,W.mapped_subst,scoped_subst;cbn [map subst_term replace_zero];
 rewrite exponent_subst,!instantiate_shift_term,!parameters_inst,?observer_ren,?ArithmeticOffsetEnvironmentSetup.parameters_inst.
 apply and_intro;[eapply transitive;[apply extend_right|exact HE]|].
 apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Lemma point_bounded P c d n k E : bounded (point P c d n k E).
Proof. apply bounded_imp;[constructor|apply bounded_imp;[apply fact_bounded|apply certificate_bounded]]. Qed.
Lemma point_rename P c d n k E f : rename_formula f (point P c d n k E)=point (rename_parameters f P) (rename_term f c) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold point;cbn [rename_formula];rewrite source_scoped_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst P c d n k E f : subst_formula f (point P c d n k E)=point (subst_parameters f P) (subst_term f c) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold point;cbn [subst_formula];rewrite source_scoped_subst,certificate_subst;reflexivity. Qed.
Lemma at_bounded P c d E : bounded (at_code P c d E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename P c d E f : rename_formula f (at_code P c d E)=at_code (rename_parameters f P) (rename_term f c) (rename_term f d) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename,up_parameters_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P c d E f : subst_formula f (at_code P c d E)=at_code (subst_parameters f P) (subst_term f c) (subst_term f d) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up,up_parameters_subst;
 cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P c d E : inst E (property P c d)=at_code P c d E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P c d f : rename_formula (lift_rename f) (property P c d)=property (rename_parameters f P) (rename_term f c) (rename_term f d).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P c d : past (property P c d)=before (property (rename_parameters Datatypes.S P) (shift_term c) (shift_term d)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G (P:W.parameters) c d E n k (HU:derives G (at_code P c d E)) (cut:derives G (Le c n)) (HF:derives G (source_scoped P n k E)) : derives G (certificate P c d n k E).
Proof.
 pose (s:=fun z=>match z with 0=>k|_=>n end).
 assert (HB:forall z,z<2->derives G (Le (s z) (source_bound P))).
 { intros [|[|z]] Hz;try lia;unfold s.
   - exact (reflects G _ _ (field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] 1 HF)).
   - exact (reflects G _ _ (field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] 0 HF)). }
 pose proof (assigned 2 G (source_bound P) _ s HB HU) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H cut) HF).
Defined.
Definition prior_value G P c d E a (HP:derives G (before (property P c d) E)) (HA:derives G (Le (Succ a) E)) : derives G (at_code P c d a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition length_equal G P c d n k E q (HE:derives G (Eq n q)) (H:derives G (certificate P c d n k E)) : derives G (certificate P c d q k E).
Proof.
 pose proof (eq_subst G n q (certificate (rename_parameters Datatypes.S P) (shift_term c) (shift_term d) (Var 0) (shift_term k) (shift_term E))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE H).
Defined.
Definition arity_equal G P c d n k E q (HE:derives G (Eq k q)) (H:derives G (certificate P c d n k E)) : derives G (certificate P c d n q E).
Proof.
 pose proof (eq_subst G k q (certificate (rename_parameters Datatypes.S P) (shift_term c) (shift_term d) (shift_term n) (Var 0) (shift_term E))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE H).
Defined.
Definition input_equal G P c d n k E q (HE:derives G (Eq E q)) (H:derives G (certificate P c d n k E)) : derives G (certificate P c d n k q).
Proof.
 pose proof (eq_subst G E q (certificate (rename_parameters Datatypes.S P) (shift_term c) (shift_term d) (shift_term n) (shift_term k) (Var 0))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !parameters_inst,!instantiate_shift_term in D.
 exact (D HE H).
Defined.

Definition empty G (P:W.parameters) c d n (cut:derives G (Le c n)) (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HN:derives G (Le n (source_bound P))) (HE:derives G (Le (atom GEmpty) (source_bound P))) : derives G (certificate P c d n Zero (atom GEmpty)).
Proof.
 pose proof (ArithmeticEnvironmentShiftBounds.empty_envelope G (Add (base_bound P) (base_bound P)) (source_bound P)) as HB.
 eapply introduce;[exact HB| |].
 - exact (W.empty G P c d n HM cut HN HE).
 - apply (ArithmeticHereditaryConstructors.scope_empty G (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) (Add n d) (target_model G P (W.original G P HM))).
   eapply transitive;[eapply ArithmeticEnvironmentShiftBounds.scope_head;
    [apply ArithmeticOffsetEnvironmentBounds.source_field;exact HE|exact (ArithmeticOffsetEnvironmentBounds.length_field G _ _ _ _ HN HD)|apply ArithmeticOrderDeductions.zero|exact HB]|exact (target_cover G P (W.original G P HM))].
Defined.
Definition cons G (P:W.parameters) c d n k E a F u (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (cut:derives G (Le c n)) (HN:derives G (Le n (source_bound P))) (HK:derives G (Le (Succ k) (source_bound P)))
 (HE:derives G (Le (binary GExtend E a) (source_bound P)))
 (HB:derives G (envelope (exponent P E) F)) (HP:derives G (W.mapped P c d E F))
 (HC:derives G (scoped P (Add n d) k F))
 (HA:derives G (ArithmeticCheckerFacts.fact (base_table P) (Succ (base_bound P)) Scope [n;a]))
 (HV:derives G (envelope (ArithmeticOffsetShiftEnvelopes.exponent d n a) u))
 (HS:derives G (ArithmeticOffsetShiftCoherenceSetup.renamed (offset_parameters P) c d a u)) :
 derives G (certificate P c d n (Succ k) (binary GExtend E a)).
Proof.
 pose proof (ArithmeticOffsetEnvironmentBounds.length_field G _ _ _ _ HN HD) as Hsum.
 pose proof (ArithmeticEnvironmentShiftBounds.extended_envelope G (Add (base_bound P) (base_bound P)) (source_bound P) (Add n d) E a F u Hsum HB HV) as HF.
 assert (dest:derives G (scoped P (Add n d) (Succ k) (binary GExtend F u))).
 { eapply ArithmeticHereditaryConstructors.scope_extension;[exact (target_model G P (W.original G P HM))|exact HC| |].
   + exact (ArithmeticOffsetScope.scope_offset G (offset_parameters P) (base_bound P) (base_table P) n c d a u
      (coherence G P (W.original G P HM)) (base_model G P (W.original G P HM)) (offset_cover G P (W.original G P HM)) (scope_cover G P (W.original G P HM)) HD cut HA HS).
   + eapply transitive;[eapply ArithmeticEnvironmentShiftBounds.scope_head;
      [apply ArithmeticOffsetEnvironmentBounds.source_field;exact HE|exact Hsum|apply ArithmeticOffsetEnvironmentBounds.source_field;exact HK|exact HF]|exact (target_cover G P (W.original G P HM))]. }
 eapply introduce;[exact HF|exact (W.append G P c d n k E F a u HM cut HN HE dest HA HP HS)|exact dest].
Defined.

Definition from_parent G (P:W.parameters) c d n k E a F
 (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (cut:derives G (Le c n)) (HN:derives G (Le n (source_bound P))) (HK:derives G (Le (Succ k) (source_bound P)))
 (HE:derives G (Le (binary GExtend E a) (source_bound P)))
 (HB:derives G (envelope (exponent P E) F)) (HP:derives G (W.mapped P c d E F))
 (HC:derives G (scoped P (Add n d) k F))
 (HA:derives G (ArithmeticCheckerFacts.fact (base_table P) (Succ (base_bound P)) Scope [n;a])) :
 derives G (certificate P c d n (Succ k) (binary GExtend E a)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD;cbn [rename_formula] in PD.
 pose proof (renaming _ _ Datatypes.S cut) as sel;cbn [rename_formula] in sel.
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula rename_term] in PK.
 pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite ArithmeticCheckerFacts.fact_rename in PA;cbn [map] in PA.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite envelope_rename,exponent_rename in PB.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite W.mapped_rename in PP.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite scoped_rename in PC;cbn [rename_term] in PC.
 pose proof (ArithmeticOffsetShiftTotality.shift_total G (base_bound P) (base_table P) (offset_bound P) (syntax_table P) (offset_table P) d n c a
  (base_model G P (W.original G P HM)) (ArithmeticOffsetShiftCoherenceSetup.original_model G _ (coherence G P (W.original G P HM)))
  (ArithmeticOffsetShiftCoherenceSetup.offset_model G _ (coherence G P (W.original G P HM))) (offset_cover G P (W.original G P HM)) HD cut HA) as HV.
 eapply ex_elim;[exact HV|].
 unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
 eapply cons;
 [relax PM|relax PD|relax sel|relax PN|relax PK|relax PE|relax PB|relax PP|relax PC|relax PA| |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition append G (P:W.parameters) c d n k E a
 (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (cut:derives G (Le c n)) (HN:derives G (Le n (source_bound P))) (HK:derives G (Le (Succ k) (source_bound P)))
 (HE:derives G (Le (binary GExtend E a) (source_bound P)))
 (HP:derives G (certificate P c d n k E))
 (HA:derives G (ArithmeticCheckerFacts.fact (base_table P) (Succ (base_bound P)) Scope [n;a])) :
 derives G (certificate P c d n (Succ k) (binary GExtend E a)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD;cbn [rename_formula] in PD.
 pose proof (renaming _ _ Datatypes.S cut) as sel;cbn [rename_formula] in sel.
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula rename_term] in PK.
 pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite ArithmeticCheckerFacts.fact_rename in PA;cbn [map] in PA.
 eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
 eapply from_parent;[relax PM|relax PD|relax sel|relax PN|relax PK|relax PE| | | |relax PA].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.

Definition empty_step G (P:W.parameters) c d n k E (cut:derives G (Le c n)) (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (BE:derives G (Le E (source_bound P))) :
 branch scope_empty G (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P))
 (query EnvScope [n;k;E]) (certificate P c d n k E).
Proof.
 pose proof (push 1 (source_bound P) G _ cut) as pc;unfold raise in pc;cbn [rename_formula] in pc.
 pose proof (push 1 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (source_bound P) G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 1 (source_bound P) G _ BE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
 unfold branch,raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
    pose proof (argument C scope_empty (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C scope_empty (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_empty (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Zero;atom GEmpty] [n;k;E] 2 eq_refl (here _ _)) as HE end.
 eapply input_equal;[exact HE|];eapply arity_equal;[exact HK|];eapply length_equal;[exact HN|].
 eapply empty;[eapply right_equality;[apply symmetry;exact HN|relax pc]|relax PM|relax PD| |].
 - apply under;exact (variable_bound 1 (source_bound P) G 0 ltac:(lia)).
 - eapply left_equality;[apply symmetry;exact HE|relax PE].
Defined.
Definition extension_step G (P:W.parameters) c d n k E (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (cut:derives G (Le c n)) (HP:derives G (before (property P c d) E)) (BK:derives G (Le k (source_bound P))) (BE:derives G (Le E (source_bound P))) :
 branch scope_extension G (source_bound P) (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P))
 (query EnvScope [n;k;E]) (certificate P c d n k E).
Proof.
 pose proof (push 4 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (source_bound P) G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 4 (source_bound P) G _ cut) as pc;unfold raise in pc;cbn [rename_formula] in pc.
 pose proof (push 4 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 (source_bound P) G _ BK) as PK;unfold raise in PK;cbn [rename_formula] in PK.
 pose proof (push 4 (source_bound P) G _ BE) as PE;unfold raise in PE;cbn [rename_formula] in PE.
 unfold branch,raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
    pose proof (argument C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 0 eq_refl (here _ _)) as HN;
    pose proof (argument C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 1 eq_refl (here _ _)) as HK;
    pose proof (argument C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (slot EnvScope)
      [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;k;E] 2 eq_refl (here _ _)) as HE;
   pose proof (recursive_premise C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (query EnvScope [n;k;E])
    0 (slot EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
   pose proof (external_premise C scope_extension (base_table P) (Succ (base_bound P)) (source_table P) (Succ (source_bound P)) (query EnvScope [n;k;E])
    0 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
   assert (IH:derives C (at_code (up_parameters 4 P) (up 4 c) (up 4 d) (Var 2)))
    by (eapply prior_value;[relax PP|eapply right_equality;[exact HE|apply first_bound]]);
   assert (cut4:derives C (Le (up 4 c) (Var 0))) by (eapply right_equality;[apply symmetry;exact HN|relax pc]);
   pose proof (use_at C (up_parameters 4 P) (up 4 c) (up 4 d) (Var 2) (Var 0) (Var 1) IH cut4 HC) as Hparent end.
 eapply input_equal;[exact HE|];eapply arity_equal;[exact HK|];eapply length_equal;[exact HN|].
 eapply append;[relax PM|relax PD|exact cut4| | | |exact Hparent|exact HA].
 - apply under;exact (variable_bound 4 (source_bound P) G 0 ltac:(lia)).
 - eapply left_equality;[apply symmetry;exact HK|relax PK].
 - eapply left_equality;[apply symmetry;exact HE|relax PE].
Defined.

Definition point_step G (P:W.parameters) c d E n k (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (cut:derives G (Le c n)) (HP:derives G (before (property P c d) E)) (HF:derives G (source_scoped P n k E)) : derives G (certificate P c d n k E).
Proof.
 assert (BK:derives G (Le k (source_bound P))) by
  (apply reflects;exact (ArithmeticCheckerFacts.field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] 1 HF)).
 assert (BE:derives G (Le E (source_bound P))) by
  (apply reflects;exact (ArithmeticCheckerFacts.field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] 2 HF)).
 eapply cases;[|exact (source_model G P (W.original G P HM))|exact HF].
 split;[exact (empty_step G P c d n k E cut HM HD BE)|].
 split;[exact (extension_step G P c d n k E HM HD cut HP BK BE)|exact tt].
Defined.
Definition at_step G (P:W.parameters) c d E (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HP:derives G (before (property P c d) E)) : derives G (at_code P c d E).
Proof.
 pose proof (push 2 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (source_bound P) G _ HD) as PD;unfold raise in PD;cbn [rename_formula] in PD.
 pose proof (push 2 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PD|apply under,here|relax PP|apply here].
Defined.
Definition all_total G (P:W.parameters) c d (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P))) : derives G (All (property P c d)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD;cbn [rename_formula] in PD.
 apply all_intro,imp_intro;eapply at_step;[relax PM|relax PD|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P c d)) end.
 apply here.
Defined.
Definition map_total G (P:W.parameters) c d n k E (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (cut:derives G (Le c n)) (HF:derives G (source_scoped P n k E)) : derives G (certificate P c d n k E).
Proof.
 pose proof (all_elim G _ E (all_total G P c d HM HD)) as HP;rewrite property_inst in HP.
 exact (use_at G P c d E n k HP cut HF).
Defined.
End Construction.

Definition certificate P:=Construction.certificate (W.Frame P None).
Definition map_total G P c d n k E:=Construction.map_total G (W.Frame P None) c d n k E.
Definition unit_certificate P M c n k E:=Construction.certificate (W.Frame P (Some M)) c (Succ Zero) n k E.
Definition unit_map G P M c n k E:=Construction.map_total G (W.Frame P (Some M)) c (Succ Zero) n k E.
End ArithmeticFusedCapturedReindex.
Print Assumptions ArithmeticFusedCapturedReindex.map_total.
Print Assumptions ArithmeticFusedCapturedReindex.unit_map.
