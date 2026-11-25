(** Bounded target-code induction for the ORIGINAL counted Standard substitution theorem. The output is an actual Standard fact with an existential count bounded by the structural charge; the original target scope, node graph and reducing replacement invariant are explicit inputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedReplacementSyntax ArithmeticCountedReplacementOperations ArithmeticStandardSubstitutionBudget ArithmeticTermNodesProgram ArithmeticStandardProgram.
Module ArithmeticCountedStandardSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup.

Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.
Definition base P:=Add (old_standard_bound P) (Add (nodes_bound P) (Add (sub_bound P) (replacement_bound P))).
Definition scope P n t:=fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [Succ n;t].
Lemma scope_bounded P n t : bounded (scope P n t).
Proof. apply fact_bounded. Qed.
Lemma scope_rename P n t f : rename_formula f (scope P n t)=scope (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. unfold scope;rewrite fact_rename;reflexivity. Qed.
Lemma scope_subst P n t f : subst_formula f (scope P n t)=scope (subst_parameters f P) (subst_term f n) (subst_term f t).
Proof. unfold scope;rewrite fact_subst;reflexivity. Qed.
Definition source P n t j s:=ArithmeticStandardProgram.fact (old_standard_bound P) (old_standard_table P) (Succ n) t j s.
Lemma source_bounded P n t j s : bounded (source P n t j s).
Proof. apply ArithmeticStandardProgram.fact_bounded. Qed.
Lemma source_rename P n t j s f : rename_formula f (source P n t j s)=source (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f s).
Proof. unfold source;rewrite ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma source_subst P n t j s f : subst_formula f (source P n t j s)=source (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f s).
Proof. unfold source;rewrite ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Definition size P t s:=ArithmeticTermNodesProgram.fact (nodes_bound P) (nodes_table P) t s.
Lemma size_bounded P t s : bounded (size P t s).
Proof. apply ArithmeticTermNodesProgram.fact_bounded. Qed.
Lemma size_rename P t s f : rename_formula f (size P t s)=size (rename_parameters f P) (rename_term f t) (rename_term f s).
Proof. unfold size;rewrite ArithmeticTermNodesProgram.fact_rename;reflexivity. Qed.
Lemma size_subst P t s f : subst_formula f (size P t s)=size (subst_parameters f P) (subst_term f t) (subst_term f s).
Proof. unfold size;rewrite ArithmeticTermNodesProgram.fact_subst;reflexivity. Qed.
Definition substituted P k v t u:=fact (sub_table P) (Succ (sub_bound P)) Substitute [k;v;t;u].
Lemma substituted_bounded P k v t u : bounded (substituted P k v t u).
Proof. apply fact_bounded. Qed.
Lemma substituted_rename P k v t u f : rename_formula f (substituted P k v t u)=substituted (rename_parameters f P) (rename_term f k) (rename_term f v) (rename_term f t) (rename_term f u).
Proof. unfold substituted;rewrite fact_rename;reflexivity. Qed.
Lemma substituted_subst P k v t u f : subst_formula f (substituted P k v t u)=substituted (subst_parameters f P) (subst_term f k) (subst_term f v) (subst_term f t) (subst_term f u).
Proof. unfold substituted;rewrite fact_subst;reflexivity. Qed.
Definition replacement P n u v l:=ArithmeticCountedReplacementSyntax.valid P n u v l.
Lemma replacement_bounded P n u v l : bounded (replacement P n u v l).
Proof. apply ArithmeticCountedReplacementSyntax.valid_bounded. Qed.
Lemma replacement_rename P n u v l f : rename_formula f (replacement P n u v l)=replacement (rename_parameters f P) (rename_term f n) (rename_term f u) (rename_term f v) (rename_term f l).
Proof. unfold replacement;rewrite ArithmeticCountedReplacementSyntax.valid_rename;reflexivity. Qed.
Lemma replacement_subst P n u v l f : subst_formula f (replacement P n u v l)=replacement (subst_parameters f P) (subst_term f n) (subst_term f u) (subst_term f v) (subst_term f l).
Proof. unfold replacement;rewrite ArithmeticCountedReplacementSyntax.valid_subst;reflexivity. Qed.
Definition output P n a c b:=ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n a c b.
Lemma output_bounded P n a c b : bounded (output P n a c b).
Proof. apply ArithmeticStandardProgram.fact_bounded. Qed.
Lemma output_rename P n a c b f : rename_formula f (output P n a c b)=output (rename_parameters f P) (rename_term f n) (rename_term f a) (rename_term f c) (rename_term f b).
Proof. unfold output;rewrite ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma output_subst P n a c b f : subst_formula f (output P n a c b)=output (subst_parameters f P) (subst_term f n) (subst_term f a) (subst_term f c) (subst_term f b).
Proof. unfold output;rewrite ArithmeticStandardProgram.fact_subst;reflexivity. Qed.

Definition result P n a b j s l:=BEx (ArithmeticStandardSubstitutionBudget.charge j s l)
 (output (rename_parameters Datatypes.S P) (shift_term n) (shift_term a) (Var 0) (shift_term b)).
Lemma result_bounded P n a b j s l : bounded (result P n a b j s l).
Proof. apply bounded_ex,output_bounded. Qed.
Lemma result_rename P n a b j s l f : rename_formula f (result P n a b j s l)=result (rename_parameters f P) (rename_term f n) (rename_term f a) (rename_term f b) (rename_term f j) (rename_term f s) (rename_term f l).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite output_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma result_subst P n a b j s l f : subst_formula f (result P n a b j s l)=result (subst_parameters f P) (subst_term f n) (subst_term f a) (subst_term f b) (subst_term f j) (subst_term f s) (subst_term f l).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite output_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition result_intro G P n a b j s l c (HC:derives G (Le c (ArithmeticStandardSubstitutionBudget.charge j s l)))
 (HF:derives G (output P n a c b)) : derives G (result P n a b j s l).
Proof.
 apply (ex_intro _ _ c);cbn [inst subst_formula subst_term replace_zero];rewrite output_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[exact HC|exact HF].
Defined.
Definition point P s n k u v l t j z a b:=Imp (Le k n) (Imp (replacement P n u v l)
 (Imp (scope P n s) (Imp (source P n t j s) (Imp (size P s z)
 (Imp (substituted P k u t a) (Imp (substituted P k v s b) (result P n a b j z l))))))).
Definition at_code P s:=alls 10 (base P)
 (point (up_parameters 10 P) (up 10 s) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P s n k u v l t j z a b : bounded (point P s n k u v l t j z a b).
Proof. unfold point;apply bounded_imp;[constructor|apply bounded_imp;[apply replacement_bounded|apply bounded_imp;[apply scope_bounded|apply bounded_imp;[apply source_bounded|apply bounded_imp;[apply size_bounded|apply bounded_imp;[apply substituted_bounded|apply bounded_imp;[apply substituted_bounded|apply result_bounded]]]]]]]. Qed.
Lemma at_bounded P s : bounded (at_code P s).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P s n k u v l t j z a b f : rename_formula f (point P s n k u v l t j z a b)=point (rename_parameters f P) (rename_term f s) (rename_term f n) (rename_term f k) (rename_term f u) (rename_term f v) (rename_term f l) (rename_term f t) (rename_term f j) (rename_term f z) (rename_term f a) (rename_term f b).
Proof. unfold point;cbn [rename_formula];rewrite replacement_rename,scope_rename,source_rename,size_rename,!substituted_rename,result_rename;reflexivity. Qed.
Lemma at_rename P s f : rename_formula f (at_code P s)=at_code (rename_parameters f P) (rename_term f s).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst P s n k u v l t j z a b f : subst_formula f (point P s n k u v l t j z a b)=point (subst_parameters f P) (subst_term f s) (subst_term f n) (subst_term f k) (subst_term f u) (subst_term f v) (subst_term f l) (subst_term f t) (subst_term f j) (subst_term f z) (subst_term f a) (subst_term f b).
Proof. unfold point;cbn [subst_formula];rewrite replacement_subst,scope_subst,source_subst,size_subst,!substituted_subst,result_subst;reflexivity. Qed.
Lemma at_subst P s f : subst_formula f (at_code P s)=at_code (subst_parameters f P) (subst_term f s).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.

Lemma property_inst P s : inst s (property P)=at_code P s.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition source_cover G P : derives G (Le (old_standard_bound P) (base P)).
Proof. apply extend_right. Defined.
Definition nodes_cover G P : derives G (Le (nodes_bound P) (base P)).
Proof. eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition sub_cover G P : derives G (Le (sub_bound P) (base P)).
Proof. eapply transitive;[apply extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]. Defined.
Definition replacement_cover G P : derives G (Le (replacement_bound P) (base P)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;apply ArithmeticDigitBounds.extend_left]. Defined.
Definition source_field G P n t j s x (HF:derives G (source P n t j s)) : derives G (Le (nth x [Succ n;t;j;s] Zero) (base P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (old_standard_table P) (Succ (old_standard_bound P)) Context [Succ n;t;j;s] x HF)|apply source_cover]. Defined.
Definition sub_field G P k v t u x (HF:derives G (substituted P k v t u)) : derives G (Le (nth x [k;v;t;u] Zero) (base P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (sub_table P) (Succ (sub_bound P)) Substitute [k;v;t;u] x HF)|apply sub_cover]. Defined.
Definition size_field G P t s (HF:derives G (size P t s)) : derives G (Le s (base P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (nodes_table P) (Succ (nodes_bound P)) Context [t;s] 1 HF)|apply nodes_cover]. Defined.
Definition use_at G P s n k u v l t j z a b (HA:derives G (at_code P s))
 (HK:derives G (Le k n)) (HV:derives G (replacement P n u v l)) (HS:derives G (scope P n s))
 (HF:derives G (source P n t j s)) (HN:derives G (size P s z))
 (HI:derives G (substituted P k u t a)) (HO:derives G (substituted P k v s b)) : derives G (result P n a b j z l).
Proof.
 pose (f:=fun x=>match x with 0=>b|1=>a|2=>z|3=>j|4=>t|5=>l|6=>v|7=>u|8=>k|_=>n end).
 assert (HB:forall x,x<10->derives G (Le (f x) (base P))).
 { intros [|[|[|[|[|[|[|[|[|[|x]]]]]]]]]] HX;try lia;unfold f.
 - exact (sub_field G P k v s b 3 HO).
 - exact (sub_field G P k u t a 3 HI).
 - exact (size_field G P s z HN).
 - exact (source_field G P n t j s 2 HF).
 - exact (source_field G P n t j s 1 HF).
 - eapply transitive;[exact (ArithmeticCountedReplacementOperations.count_bound G P n u v l HV)|apply replacement_cover].
 - exact (sub_field G P k v s b 1 HO).
 - exact (sub_field G P k u t a 1 HI).
 - exact (sub_field G P k u t a 0 HI).
 - apply forget_successor;exact (source_field G P n t j s 0 HF). }
 pose proof (assigned 10 G (base P) _ f HB HA) as D;rewrite point_subst,parameters_assign,assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ D HK) HV) HS) HF) HN) HI) HO).
Defined.
Definition prior_value G P s t (HP:derives G (before (property P) s)) (HT:derives G (Le (Succ t) s)) : derives G (at_code P t).
Proof. pose proof (use_row G _ s t HP HT) as D;rewrite property_inst in D;exact D. Defined.

End ArithmeticCountedStandardSyntax.
