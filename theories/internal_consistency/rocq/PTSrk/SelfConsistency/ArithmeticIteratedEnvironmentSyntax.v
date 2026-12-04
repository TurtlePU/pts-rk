(** Bounded append output with its source-dependent envelope and original scope of the summed length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticIteratedEnvironmentSetup ArithmeticWitnessAssignments ArithmeticEnvironmentAppendShiftSyntax ArithmeticOffsetEnvironmentSyntax.
Module ArithmeticIteratedEnvironmentSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.
Import ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Definition mapped P d E M:=ArithmeticOffsetEnvironmentSyntax.mapped (offset_parameters P) d E M.
Definition identity P d I:=fact (completion_worker P) (Succ (completion_bound P)) (slot Identity) [d;I].
Definition appended P M I L:=ArithmeticEnvironmentAppendSyntax.appended (append_parameters P) M I L.
Definition scoped P n k L:=fact (target_table P) (Succ (target_bound P)) (slot EnvScope) [n;k;L].
Definition source_scoped P n k E:=fact (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E].
Definition envshift P E F:=ArithmeticEnvironmentAppendShiftSyntax.envshift (append_parameters P) E F.
Lemma mapped_rename P d E M f : rename_formula f (mapped P d E M)=mapped (rename_parameters f P) (rename_term f d) (rename_term f E) (rename_term f M).
Proof. unfold mapped;rewrite ArithmeticOffsetEnvironmentSyntax.mapped_rename;reflexivity. Qed.
Lemma mapped_subst P d E M f : subst_formula f (mapped P d E M)=mapped (subst_parameters f P) (subst_term f d) (subst_term f E) (subst_term f M).
Proof. unfold mapped;rewrite ArithmeticOffsetEnvironmentSyntax.mapped_subst;reflexivity. Qed.
Lemma identity_rename P d I f : rename_formula f (identity P d I)=identity (rename_parameters f P) (rename_term f d) (rename_term f I).
Proof. unfold identity;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma identity_subst P d I f : subst_formula f (identity P d I)=identity (subst_parameters f P) (subst_term f d) (subst_term f I).
Proof. unfold identity;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma appended_rename P M I L f : rename_formula f (appended P M I L)=appended (rename_parameters f P) (rename_term f M) (rename_term f I) (rename_term f L).
Proof. unfold appended;rewrite ArithmeticEnvironmentAppendSyntax.appended_rename;reflexivity. Qed.
Lemma appended_subst P M I L f : subst_formula f (appended P M I L)=appended (subst_parameters f P) (subst_term f M) (subst_term f I) (subst_term f L).
Proof. unfold appended;rewrite ArithmeticEnvironmentAppendSyntax.appended_subst;reflexivity. Qed.
Lemma scoped_rename P n k L f : rename_formula f (scoped P n k L)=scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f L).
Proof. unfold scoped;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma scoped_subst P n k L f : subst_formula f (scoped P n k L)=scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f L).
Proof. unfold scoped;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma source_scoped_rename P n k E f : rename_formula f (source_scoped P n k E)=source_scoped (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold source_scoped;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma source_scoped_subst P n k E f : subst_formula f (source_scoped P n k E)=source_scoped (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold source_scoped;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma envshift_rename P E F f : rename_formula f (envshift P E F)=envshift (rename_parameters f P) (rename_term f E) (rename_term f F).
Proof. unfold envshift;rewrite ArithmeticEnvironmentAppendShiftSyntax.envshift_rename;reflexivity. Qed.
Lemma envshift_subst P E F f : subst_formula f (envshift P E F)=envshift (subst_parameters f P) (subst_term f E) (subst_term f F).
Proof. unfold envshift;rewrite ArithmeticEnvironmentAppendShiftSyntax.envshift_subst;reflexivity. Qed.
Definition point P d E L M I:=And (mapped P d E M) (And (identity P d I) (appended P M I L)).
Definition represented P d E L:=exists_block 2 (completion_bound P) (point (up_parameters 2 P) (up 2 d) (up 2 E) (up 2 L) (Var 1) (Var 0)).
Lemma point_bounded P d E L M I : bounded (point P d E L M I).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma represented_bounded P d E L : bounded (represented P d E L).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P d E L M I f : rename_formula f (point P d E L M I)=point (rename_parameters f P) (rename_term f d) (rename_term f E) (rename_term f L) (rename_term f M) (rename_term f I).
Proof. unfold point;cbn [rename_formula];rewrite mapped_rename,identity_rename,appended_rename;reflexivity. Qed.
Lemma point_subst P d E L M I f : subst_formula f (point P d E L M I)=point (subst_parameters f P) (subst_term f d) (subst_term f E) (subst_term f L) (subst_term f M) (subst_term f I).
Proof. unfold point;cbn [subst_formula];rewrite mapped_subst,identity_subst,appended_subst;reflexivity. Qed.
Lemma represented_rename P d E L f : rename_formula f (represented P d E L)=represented (rename_parameters f P) (rename_term f d) (rename_term f E) (rename_term f L).
Proof. unfold represented;rewrite block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma represented_subst P d E L f : subst_formula f (represented P d E L)=represented (subst_parameters f P) (subst_term f d) (subst_term f E) (subst_term f L).
Proof. unfold represented;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition represent G P d E L M I (BM:derives G (Le M (completion_bound P))) (BI:derives G (Le I (completion_bound P)))
 (HM:derives G (mapped P d E M)) (HI:derives G (identity P d I)) (HL:derives G (appended P M I L)) : derives G (represented P d E L).
Proof.
 unfold represented;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>I|_=>M end)).
 - intros [|[|z]] Hz;try lia;assumption.
 - rewrite point_subst,parameters_assign,!assign_up;cbn [subst_term];apply and_intro;[exact HM|apply and_intro;assumption].
Defined.
Definition certificate P d n k E:=BEx (append_bound P)
 (And (represented (rename_parameters Datatypes.S P) (shift_term d) (shift_term E) (Var 0))
 (scoped (rename_parameters Datatypes.S P) (Add (shift_term n) (shift_term d)) (Add (shift_term k) (shift_term d)) (Var 0))).
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.
Lemma certificate_bounded P d n k E : bounded (certificate P d n k E).
Proof. apply bounded_ex,bounded_and;[apply represented_bounded|apply fact_bounded]. Qed.
Lemma certificate_rename P d n k E f : rename_formula f (certificate P d n k E)=certificate (rename_parameters f P) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite represented_rename,scoped_rename,!rename_shift,parameters_shift;cbn [rename_term lift_rename];rewrite ?rename_shift;reflexivity. Qed.
Lemma certificate_subst P d n k E f : subst_formula f (certificate P d n k E)=certificate (subst_parameters f P) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite represented_subst,scoped_subst,!lift_shift,parameters_lift;cbn [subst_term lift_subst];rewrite ?lift_shift;reflexivity. Qed.
Definition introduce G P d n k E L (BL:derives G (Le L (append_bound P)))
 (HR:derives G (represented P d E L)) (HS:derives G (scoped P (Add n d) (Add k d) L)) : derives G (certificate P d n k E).
Proof.
 apply (ex_intro _ _ L);cbn [inst subst_formula subst_term replace_zero];rewrite represented_subst,scoped_subst,parameters_inst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact BL|apply and_intro;assumption].
Defined.
End ArithmeticIteratedEnvironmentSyntax.
Print Assumptions ArithmeticIteratedEnvironmentSyntax.represent.
Print Assumptions ArithmeticIteratedEnvironmentSyntax.introduce.
