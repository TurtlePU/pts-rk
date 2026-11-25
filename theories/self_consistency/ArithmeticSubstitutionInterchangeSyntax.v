(** Constructive original substitution interchange at j<=k. The recursive replacement link has its own fixed compact model; the three given substitutions retain their original source model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup.
Module ArithmeticSubstitutionInterchangeSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup.
Definition scope P n t:=fact (source_table P) (Succ (source_bound P)) Scope [Succ (Succ n);t].
Definition scoped P n v:=fact (input_table P) (Succ (input_bound P)) Scope [n;v].
Definition source P k v t u:=fact (source_table P) (Succ (source_bound P)) Substitute [k;v;t;u].
Definition link P k v t u:=fact (compact_table P) (Succ (compact_bound P)) Substitute [k;v;t;u].
Definition shifted P k t u:=fact (lift_table P) (Succ (lift_bound P)) Shift [k;t;u].
Definition output P k v t u:=fact (output_table P) (Succ (output_bound P)) Substitute [k;v;t;u].
Lemma scope_rename P n t f : rename_formula f (scope P n t)=scope (rename_parameters f P) (rename_term f n) (rename_term f t).
Proof. unfold scope;rewrite fact_rename;reflexivity. Qed.
Lemma scope_subst P n t f : subst_formula f (scope P n t)=scope (subst_parameters f P) (subst_term f n) (subst_term f t).
Proof. unfold scope;rewrite fact_subst;reflexivity. Qed.
Lemma scoped_rename P n v f : rename_formula f (scoped P n v)=scoped (rename_parameters f P) (rename_term f n) (rename_term f v).
Proof. unfold scoped;rewrite fact_rename;reflexivity. Qed.
Lemma scoped_subst P n v f : subst_formula f (scoped P n v)=scoped (subst_parameters f P) (subst_term f n) (subst_term f v).
Proof. unfold scoped;rewrite fact_subst;reflexivity. Qed.
Lemma source_rename P k v t u f : rename_formula f (source P k v t u)=source (rename_parameters f P) (rename_term f k) (rename_term f v) (rename_term f t) (rename_term f u).
Proof. unfold source;rewrite fact_rename;reflexivity. Qed.
Lemma source_subst P k v t u f : subst_formula f (source P k v t u)=source (subst_parameters f P) (subst_term f k) (subst_term f v) (subst_term f t) (subst_term f u).
Proof. unfold source;rewrite fact_subst;reflexivity. Qed.
Lemma link_rename P k v t u f : rename_formula f (link P k v t u)=link (rename_parameters f P) (rename_term f k) (rename_term f v) (rename_term f t) (rename_term f u).
Proof. unfold link;rewrite fact_rename;reflexivity. Qed.
Lemma link_subst P k v t u f : subst_formula f (link P k v t u)=link (subst_parameters f P) (subst_term f k) (subst_term f v) (subst_term f t) (subst_term f u).
Proof. unfold link;rewrite fact_subst;reflexivity. Qed.
Lemma shifted_rename P k t u f : rename_formula f (shifted P k t u)=shifted (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f u).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst P k t u f : subst_formula f (shifted P k t u)=shifted (subst_parameters f P) (subst_term f k) (subst_term f t) (subst_term f u).
Proof. unfold shifted;rewrite fact_subst;reflexivity. Qed.
Lemma output_rename P k v t u f : rename_formula f (output P k v t u)=output (rename_parameters f P) (rename_term f k) (rename_term f v) (rename_term f t) (rename_term f u).
Proof. unfold output;rewrite fact_rename;reflexivity. Qed.
Lemma output_subst P k v t u f : subst_formula f (output P k v t u)=output (subst_parameters f P) (subst_term f k) (subst_term f v) (subst_term f t) (subst_term f u).
Proof. unfold output;rewrite fact_subst;reflexivity. Qed.
Definition point P t n j k u v sv s x h w:=Imp (Le j k) (Imp (Le k n)
 (Imp (scope P n t) (Imp (scoped P (Succ n) u) (Imp (scoped P n v)
 (Imp (scoped P (Succ n) sv) (Imp (source P j u t s) (Imp (source P k v s x) (Imp (shifted P j v sv)
 (Imp (source P (Succ k) sv t h) (Imp (link P k v u w) (output P j w h x))))))))))).
Definition at_code P t:=alls 10 (lift_bound P)
 (point (up_parameters 10 P) (up 10 t) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P t n j k u v sv s x h w : bounded (point P t n j k u v sv s x h w).
Proof. unfold point;apply bounded_imp;[constructor|apply bounded_imp;[constructor|]].
 do 9 (apply bounded_imp;[apply fact_bounded|]);apply fact_bounded. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P t n j k u v sv s x h w f : rename_formula f (point P t n j k u v sv s x h w)=point (rename_parameters f P) (rename_term f t) (rename_term f n) (rename_term f j) (rename_term f k) (rename_term f u) (rename_term f v) (rename_term f sv) (rename_term f s) (rename_term f x) (rename_term f h) (rename_term f w).
Proof. unfold point;cbn [rename_formula];rewrite scope_rename,!scoped_rename,!source_rename,shifted_rename,link_rename,output_rename;reflexivity. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst P t n j k u v sv s x h w f : subst_formula f (point P t n j k u v sv s x h w)=point (subst_parameters f P) (subst_term f t) (subst_term f n) (subst_term f j) (subst_term f k) (subst_term f u) (subst_term f v) (subst_term f sv) (subst_term f s) (subst_term f x) (subst_term f h) (subst_term f w).
Proof. unfold point;cbn [subst_formula];rewrite scope_subst,!scoped_subst,!source_subst,shifted_subst,link_subst,output_subst;reflexivity. Qed.
Lemma at_subst P t f : subst_formula f (at_code P t)=at_code (subst_parameters f P) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.

End ArithmeticSubstitutionInterchangeSyntax.
