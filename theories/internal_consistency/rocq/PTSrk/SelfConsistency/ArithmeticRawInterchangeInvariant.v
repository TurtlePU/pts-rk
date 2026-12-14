(** One bounded source-code invariant for replacement/substitution interchange. Both environments retain actual successive iterated representations of the same base environment. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawReplacementProgram ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalUse ArithmeticIteratedEnvironmentSetup.
Module ArithmeticRawInterchangeInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Definition base_bound P:=ArithmeticIteratedEnvironmentSetup.source_bound (ArithmeticRawReplacementTotalSetup.environments (total P)).
Definition quantifier_bound P:=Add (base_bound P) (Add (input_bound P) (Add (bound P) (completion_bound P))).
Lemma quantifier_bound_rename P rho : rename_term rho (quantifier_bound P)=quantifier_bound (rename_parameters rho P).
Proof. unfold quantifier_bound;cbn [rename_term];rewrite bound_rename;reflexivity. Qed.
Lemma quantifier_bound_subst P rho : subst_term rho (quantifier_bound P)=quantifier_bound (subst_parameters rho P).
Proof. unfold quantifier_bound;cbn [subst_term];rewrite bound_subst;reflexivity. Qed.
Definition point P t n k B d E F u w s x h y:=Imp (base_scoped P n k B) ( Imp (source P (Add k d) u) ( Imp (input P Scope [Succ (Add k d);t]) ( Imp (represented P d B E) ( Imp (env_scoped P (Add n d) (Add k d) E) ( Imp (represented P (Succ d) B F) ( Imp (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F) ( Imp (aligned P d E F) ( Imp (selected P d F) ( Imp (input P Substitute [d;u;t;s]) ( Imp (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x]) ( Imp (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h]) ( Imp (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]) ( Imp (target P Substitute [d;w;h;y]) (Eq y x)))))))))))))).
Definition at_code P t:=alls 12 (quantifier_bound P) (point (up_parameters 12 P) (up 12 t) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P t n k B d E F u w s x h y : bounded (point P t n k B d E F u w s x h y).
Proof. unfold point;apply bounded_imp;[apply base_scoped_bounded|];apply bounded_imp;[apply source_bounded|];apply bounded_imp;[apply input_bounded|];apply bounded_imp;[apply represented_bounded|];apply bounded_imp;[apply env_scoped_bounded|];apply bounded_imp;[apply represented_bounded|];apply bounded_imp;[apply env_scoped_bounded|];apply bounded_imp;[apply aligned_bounded|];apply bounded_imp;[apply selected_bounded|];apply bounded_imp;[apply input_bounded|];apply bounded_imp;[apply raw_bounded|];apply bounded_imp;[apply raw_bounded|];apply bounded_imp;[apply raw_bounded|];apply bounded_imp;[apply target_bounded|];constructor. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P t n k B d E F u w s x h y rho : rename_formula rho (point P t n k B d E F u w s x h y)=
 point (rename_parameters rho P) (rename_term rho t) (rename_term rho n) (rename_term rho k) (rename_term rho B) (rename_term rho d) (rename_term rho E) (rename_term rho F) (rename_term rho u) (rename_term rho w) (rename_term rho s) (rename_term rho x) (rename_term rho h) (rename_term rho y).
Proof. unfold point;cbn [rename_formula];rewrite !base_scoped_rename,!source_rename,!input_rename,!represented_rename,!env_scoped_rename,!aligned_rename,!selected_rename,!raw_rename,!target_rename;reflexivity. Qed.
Lemma at_rename P t rho : rename_formula rho (at_code P t)=at_code (rename_parameters rho P) (rename_term rho t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename,quantifier_bound_rename;reflexivity. Qed.
Lemma point_subst P t n k B d E F u w s x h y rho : subst_formula rho (point P t n k B d E F u w s x h y)=
 point (subst_parameters rho P) (subst_term rho t) (subst_term rho n) (subst_term rho k) (subst_term rho B) (subst_term rho d) (subst_term rho E) (subst_term rho F) (subst_term rho u) (subst_term rho w) (subst_term rho s) (subst_term rho x) (subst_term rho h) (subst_term rho y).
Proof. unfold point;cbn [subst_formula];rewrite !base_scoped_subst,!source_subst,!input_subst,!represented_subst,!env_scoped_subst,!aligned_subst,!selected_subst,!raw_subst,!target_subst;reflexivity. Qed.
Lemma at_subst P t rho : subst_formula rho (at_code P t)=at_code (subst_parameters rho P) (subst_term rho t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up,quantifier_bound_subst;reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P rho : rename_formula (lift_rename rho) (property P)=property (rename_parameters rho P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition base_cover G P : derives G (Le (base_bound P) (quantifier_bound P)).
Proof. apply extend_right. Defined.
Definition input_cover G P : derives G (Le (input_bound P) (quantifier_bound P)).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition raw_cover G P : derives G (Le (bound P) (quantifier_bound P)).
Proof. eapply transitive;[apply extend_right|eapply transitive;apply extend_left]. Defined.
Definition target_cover G P : derives G (Le (completion_bound P) (quantifier_bound P)).
Proof. eapply transitive;[apply extend_left|eapply transitive;apply extend_left]. Defined.
Definition base_field G P n k B j (HF:derives G (base_scoped P n k B)) : derives G (Le (nth j [n;k;B] Zero) (base_bound P)).
Proof. exact (ArithmeticRawReplacementTotalUse.base_field G (total P) n k B j HF). Defined.
Definition use_at G P t n k B d E F u w s x h y (HP:derives G (at_code P t))
 (HE:derives G (base_scoped P n k B))
 (HU:derives G (source P (Add k d) u))
 (HS:derives G (input P Scope [Succ (Add k d);t]))
 (HR:derives G (represented P d B E))
 (HC:derives G (env_scoped P (Add n d) (Add k d) E))
 (HF:derives G (represented P (Succ d) B F))
 (HD:derives G (env_scoped P (Succ (Add n d)) (Succ (Add k d)) F))
 (HA:derives G (aligned P d E F))
 (HV:derives G (selected P d F))
 (HI:derives G (input P Substitute [d;u;t;s]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y x).
Proof.
 assert (B_n:derives G (Le n (quantifier_bound P))) by (eapply transitive;[exact (base_field G P n k B 0 HE)|apply base_cover]).
 assert (B_k:derives G (Le k (quantifier_bound P))) by (eapply transitive;[exact (base_field G P n k B 1 HE)|apply base_cover]).
 assert (B_B:derives G (Le B (quantifier_bound P))) by (eapply transitive;[exact (base_field G P n k B 2 HE)|apply base_cover]).
 assert (B_d:derives G (Le d (quantifier_bound P))) by (eapply transitive;[exact (input_field G P Substitute [d;u;t;s] 0 HI)|apply input_cover]).
 assert (B_u:derives G (Le u (quantifier_bound P))) by (eapply transitive;[exact (input_field G P Substitute [d;u;t;s] 1 HI)|apply input_cover]).
 assert (B_s:derives G (Le s (quantifier_bound P))) by (eapply transitive;[exact (input_field G P Substitute [d;u;t;s] 3 HI)|apply input_cover]).
 assert (B_E:derives G (Le E (quantifier_bound P))) by (eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x] 1 HL)|apply raw_cover]).
 assert (B_F:derives G (Le F (quantifier_bound P))) by (eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h] 1 HJ)|apply raw_cover]).
 assert (B_x:derives G (Le x (quantifier_bound P))) by (eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [Add n d;E;s;x] 3 HL)|apply raw_cover]).
 assert (B_h:derives G (Le h (quantifier_bound P))) by (eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [Succ (Add n d);F;t;h] 3 HJ)|apply raw_cover]).
 assert (B_w:derives G (Le w (quantifier_bound P))) by (eapply transitive;[exact (raw_field G P ArithmeticRawReplacementProgram.Replace [Add n d;E;u;w] 3 HW)|apply raw_cover]).
 assert (B_y:derives G (Le y (quantifier_bound P))) by (eapply transitive;[exact (target_field G P Substitute [d;w;h;y] 3 HO)|apply target_cover]).
 pose proof (assigned 12 G (quantifier_bound P) _ (fun z=>match z with 0=>y|1=>h|2=>x|3=>s|4=>w|5=>u|6=>F|7=>E|8=>d|9=>B|10=>k|11=>n|_=>Zero end)
 ltac:(intros [|[|[|[|[|[|[|[|[|[|[|[|z]]]]]]]]]]]] Hz;try lia;assumption) HP) as H.
 rewrite point_subst,parameters_assign,!assign_up in H;cbn [subst_term] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HE) HU) HS) HR) HC) HF) HD) HA) HV) HI) HL) HJ) HW) HO).
Defined.

End ArithmeticRawInterchangeInvariant.
