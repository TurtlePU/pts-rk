(** Direct offsets based at a term already shifted by d agree with the
    original offset at d+e. The proof constructs each local predecessor in
    the given finite model and uses the original one-step Shift graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses
 ArithmeticOffsetShiftZero ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftExtension ArithmeticOffsetScopedFunctionality.
Module ArithmeticFusedFutureOffsetComposition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation off P d t u:=(ArithmeticOffsetSubstitutionSyntax.offset P Zero d t u).
Local Abbreviation sc P n t:=(ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) Scope [n;t]).
Local Abbreviation rn:=rename_term.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition start P n s d t u:=And (conditions P) (And (sc P n t) (And (sc P s u) (off P d t u))).
Definition point P d t u e y:=Imp (off P e u y) (off P (Add d e) t y).
Definition range P d t u e:=alls 1 (offset_bound P) (point (up_parameters 1 P) (up 1 d) (up 1 t) (up 1 u) (up 1 e) (Var 0)).
Definition row P d t u e:=Imp (Le (Add d e) (source_bound P)) (range P d t u e).
Definition property P d t u:=row (rename_parameters Datatypes.S P) (shift_term d) (shift_term t) (shift_term u) (Var 0).
Lemma start_ren P n s d t u f:rename_formula f (start P n s d t u)=start (rename_parameters f P) (rn f n) (rn f s) (rn f d) (rn f t) (rn f u).
Proof. unfold start;cbn [rename_formula];rewrite conditions_rename,!ArithmeticCheckerFacts.fact_rename,ArithmeticOffsetSubstitutionSyntax.offset_rename;reflexivity. Qed.
Lemma point_ren P d t u e y f:rename_formula f (point P d t u e y)=point (rename_parameters f P) (rn f d) (rn f t) (rn f u) (rn f e) (rn f y).
Proof. unfold point;cbn [rename_formula];rewrite !ArithmeticOffsetSubstitutionSyntax.offset_rename;reflexivity. Qed.
Lemma point_sub P d t u e y f:subst_formula f (point P d t u e y)=point (subst_parameters f P) (subst_term f d) (subst_term f t) (subst_term f u) (subst_term f e) (subst_term f y).
Proof. unfold point;cbn [subst_formula];rewrite !ArithmeticOffsetSubstitutionSyntax.offset_subst;reflexivity. Qed.
Lemma range_ren P d t u e f:rename_formula f (range P d t u e)=range (rename_parameters f P) (rn f d) (rn f t) (rn f u) (rn f e).
Proof. unfold range;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma range_sub P d t u e f:subst_formula f (range P d t u e)=range (subst_parameters f P) (subst_term f d) (subst_term f t) (subst_term f u) (subst_term f e).
Proof. unfold range;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_ren P d t u e f:rename_formula f (row P d t u e)=row (rename_parameters f P) (rn f d) (rn f t) (rn f u) (rn f e).
Proof. unfold row;cbn [rename_formula];rewrite range_ren;reflexivity. Qed.
Lemma row_sub P d t u e f:subst_formula f (row P d t u e)=row (subst_parameters f P) (subst_term f d) (subst_term f t) (subst_term f u) (subst_term f e).
Proof. unfold row;cbn [subst_formula];rewrite range_sub;reflexivity. Qed.
Lemma inst_row P d t u e:inst e (property P d t u)=row P d t u e.
Proof. unfold inst,property;rewrite row_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma step_row P d t u:subst_formula next_subst (property P d t u)=row (rename_parameters Datatypes.S P) (shift_term d) (shift_term t) (shift_term u) (Succ (Var 0)).
Proof. unfold property;rewrite row_sub,ArithmeticOffsetSubstitutionSyntax.parameters_next,!next_shift;reflexivity. Qed.
Lemma bounded_row P d t u e:bounded (row P d t u e).
Proof. apply bounded_imp;[constructor|apply alls_bounded,bounded_imp;apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Definition use G P d t u e y (R:derives G (row P d t u e)) (B:derives G (Le (Add d e) (source_bound P))) (Y:derives G (off P e u y)):derives G (off P (Add d e) t y).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 1 G _ _ (fun _=>y) ltac:(intros;exact (ArithmeticOffsetSubstitutionSyntax.field G P Zero e u y 3 Y)) (imp_elim _ _ _ R B)) as X.
 rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in X;exact (imp_elim _ _ _ X Y).
Defined.
Definition origin G P n s d t u y (H:derives G (start P n s d t u)) (Y:derives G (off P Zero u y)):derives G (off P (Add d Zero) t y).
Proof. pose proof (ArithmeticOffsetShiftZero.zero_identity _ (coherence P) Zero u y (coherence_conditions _ _ ltac:(field H)) Y) as U.
 eapply ArithmeticFactTransport.transport;[|field H]. split;[apply eq_reflexivity|split;[apply symmetry,arithmetic,addition_zero|split;[apply eq_reflexivity|split;[apply symmetry;exact U|exact tt]]]].
Defined.
Definition base G P n s d t u (H:derives G (start P n s d t u)):derives G (row P d t u Zero).
Proof. apply imp_intro;pose proof (push 1 (offset_bound P) _ _ (under _ (Le (Add d Zero) (source_bound P)) _ H)) as PH;unfold raise in PH;rewrite start_ren in PH.
 apply introduce,imp_intro;eapply origin;[apply under;exact PH|apply here]. Defined.
Definition follows G P n s d t u e x y (H:derives G (start P n s d t u)) (I:derives G (row P d t u e))
 (B:derives G (Le (Add d (Succ e)) (source_bound P))) (X:derives G (off P e u x)) (Y:derives G (off P (Succ e) u y)):derives G (off P (Add d (Succ e)) t y).
Proof.
 assert (B':derives G (Le (Succ (Add d e)) (source_bound P))) by (eapply left_equality;[apply arithmetic,addition_successor|exact B]).
 pose proof (ArithmeticOffsetShiftCoherence.adjacent _ (coherence P) Zero e u x y (coherence_conditions _ _ ltac:(field H)) X Y) as sy.
 pose proof (use _ P d t u e x I (ArithmeticCallBounds.forget_successor _ _ _ B') X) as ox.
 pose proof (ArithmeticOffsetShiftExtension.advance _ P n Zero (Add d e) t x y ltac:(field H) B' (zero _ _) ltac:(field H) ox sy) as oy.
 eapply ArithmeticFactTransport.transport;[|exact oy]. split;[apply eq_reflexivity|split;[apply symmetry,arithmetic,addition_successor|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition at_next G P n s d t u e y (H:derives G (start P n s d t u)) (I:derives G (row P d t u e))
 (B:derives G (Le (Add d (Succ e)) (source_bound P))) (Y:derives G (off P (Succ e) u y)):derives G (off P (Add d (Succ e)) t y).
Proof.
 assert (eB:derives G (Le e (source_bound P))) by (eapply ArithmeticCallBounds.forget_successor;eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B]).
 pose proof (renaming _ _ Datatypes.S H) as HH;rewrite start_ren in HH. pose proof (renaming _ _ Datatypes.S I) as II;rewrite row_ren in II.
 pose proof (renaming _ _ Datatypes.S B) as BB. pose proof (renaming _ _ Datatypes.S Y) as YY;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename in YY.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one _ P s Zero e u ltac:(field H) eB (zero _ _) ltac:(field H))|].
 unfold shift_formula;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename.
 eapply (follows _ (rename_parameters Datatypes.S P) (shift_term n) (shift_term s) (shift_term d) (shift_term t) (shift_term u) (shift_term e) (Var 0) (shift_term y));
 [apply under;exact HH|apply under;exact II|apply under;exact BB|eapply and_right;apply here|apply under;exact YY]. Defined.
Definition step G P n s d t u e (H:derives G (start P n s d t u)) (I:derives G (row P d t u e)):derives G (row P d t u (Succ e)).
Proof.
 pose (B:=Le (Add d (Succ e)) (source_bound P));pose (b:=offset_bound P).
 pose proof (push 1 b (B::G) _ (under _ B _ H)) as HH;unfold raise in HH;rewrite start_ren in HH.
 pose proof (push 1 b (B::G) _ (under _ B _ I)) as II;unfold raise in II;rewrite row_ren in II.
 pose proof (push 1 b (B::G) _ (here G B)) as BB.
 apply imp_intro,introduce,imp_intro;eapply (at_next _ (up_parameters 1 P) (up 1 n) (up 1 s) (up 1 d) (up 1 t) (up 1 u) (up 1 e) (Var 0));
 [apply under;exact HH|apply under;exact II|apply under;exact BB|apply here]. Defined.
Definition all G P n s d t u (H:derives G (start P n s d t u)):derives G (All (property P d t u)).
Proof. pose proof (renaming _ _ Datatypes.S H) as HH;rewrite start_ren in HH.
 apply induct;[apply bounded_row|rewrite inst_row;exact (base _ P n s d t u H)|apply all_intro,imp_intro;rewrite step_row;eapply step;[apply under;exact HH|apply here]]. Defined.
Definition compose G P n s d t u e y (H:derives G (start P n s d t u)) (B:derives G (Le (Add d e) (source_bound P))) (Y:derives G (off P e u y)):derives G (off P (Add d e) t y).
Proof. pose proof (all_elim G _ e (all G P n s d t u H)) as I;rewrite inst_row in I;exact (use _ P d t u e y I B Y). Defined.
Definition tail_at G P n s d t u e y z (H:derives G (start P n s d t u)) (B:derives G (Le (Add d e) (source_bound P)))
 (Y:derives G (off P (Add d e) t y)) (Z:derives G (off P e u z)):derives G (off P e u y).
Proof. pose proof (compose G P n s d t u e z H B Z) as Q.
 pose proof (ArithmeticOffsetScopedFunctionality.unique _ P n Zero (Add d e) t z y ltac:(field H) B (zero _ _) ltac:(field H) Q Y) as eq.
 eapply ArithmeticFactTransport.transport;[|exact Z];do 3 (split;[apply eq_reflexivity|]);split;[exact eq|exact tt]. Defined.
Definition recover G P n s d t u e y (H:derives G (start P n s d t u)) (B:derives G (Le (Add d e) (source_bound P)))
 (Y:derives G (off P (Add d e) t y)):derives G (off P e u y).
Proof. pose proof (renaming _ _ Datatypes.S H) as HH;rewrite start_ren in HH.
 pose proof (renaming _ _ Datatypes.S B) as BB;pose proof (renaming _ _ Datatypes.S Y) as YY;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename in YY.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one _ P s Zero e u ltac:(field H)
 (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _) B) (zero _ _) ltac:(field H))|].
 unfold shift_formula;rewrite ArithmeticOffsetSubstitutionSyntax.offset_rename.
 eapply (tail_at _ (rename_parameters Datatypes.S P) (shift_term n) (shift_term s) (shift_term d) (shift_term t) (shift_term u) (shift_term e) (shift_term y) (Var 0));
 [apply under;exact HH|apply under;exact BB|apply under;exact YY|eapply and_right;apply here]. Defined.
End ArithmeticFusedFutureOffsetComposition.
Print Assumptions ArithmeticFusedFutureOffsetComposition.compose.

Print Assumptions ArithmeticFusedFutureOffsetComposition.recover.
