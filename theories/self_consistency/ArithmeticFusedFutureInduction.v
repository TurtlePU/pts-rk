(** A bounded EA induction compares any observed rank-r replacement with all
    its observations at later target depths. Intermediate runs may come from
    any target contexts. They only supply successful operations, with no
    assumed comparison or typing of their outputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCallBounds ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax
 ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticFusedFutureNaturality.
Module ArithmeticFusedFutureInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation kr:=ArithmeticHereditaryNaturalitySetup.rename_parameters.
Local Abbreviation ks:=ArithmeticHereditaryNaturalitySetup.subst_parameters.
Local Abbreviation ku:=ArithmeticHereditaryNaturalitySetup.up_parameters.
Local Abbreviation lr:=ArithmeticOffsetEnvironmentSetup.rename_parameters.
Local Abbreviation ls:=ArithmeticOffsetEnvironmentSetup.subst_parameters.
Local Abbreviation lu:=ArithmeticOffsetEnvironmentSetup.up_parameters.
Local Abbreviation pr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation ps:=ArithmeticTypingOffsetParameters.subst_parameters.
Local Abbreviation pu:=ArithmeticTypingOffsetParameters.up_parameters.
Local Abbreviation mapenv:=ArithmeticOffsetEnvironmentSyntax.mapped.
Local Abbreviation run:=ArithmeticFusedFutureNaturality.run.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation models:=ArithmeticFusedFutureNaturality.aligned.
Local Abbreviation ub:=ArithmeticHereditaryNaturalitySetup.worker_bound.
Local Abbreviation eb:=ArithmeticOffsetEnvironmentSetup.map_bound.
Local Abbreviation ob P:=(ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions P)).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition box K L:=Add (ub K) (eb L).
Definition observed K L r n E t d F y:=And (mapenv L d E F) (run K r (Add n d) F t y).
Definition at_depth K L r n E t d:=exists_block 2 (box K L) (observed (ku 2 K) (lu 2 L) (up 2 r) (up 2 n) (up 2 E) (up 2 t) (up 2 d) (Var 1) (Var 0)).
Definition available K L h r n E t:=BAll h (at_depth (kr Datatypes.S K) (lr Datatypes.S L) (shift_term r) (shift_term n) (shift_term E) (shift_term t) (Var 0)).
Definition start K L P h r n E t s:=And (models K L P) (And (sc P n s) (And (run K r n E t s) (Le h (ob P)))).
Definition point K L P r n E t s d F y:=Imp (observed K L r n E t d F y) (off P Zero d s y).
Definition row K L P h r n E t s d:=Imp (Le d h) (alls 2 (box K L)
 (point (ku 2 K) (lu 2 L) (pu 2 P) (up 2 r) (up 2 n) (up 2 E) (up 2 t) (up 2 s) (up 2 d) (Var 1) (Var 0))).
Definition invariant K L P h r n E t s:=row (kr Datatypes.S K) (lr Datatypes.S L) (pr Datatypes.S P) (shift_term h) (shift_term r) (shift_term n)
 (shift_term E) (shift_term t) (shift_term s) (Var 0).
Lemma models_ren K L P g:rename_formula g (models K L P)=models (kr g K) (lr g L) (pr g P).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticHereditaryNaturalitySetup.conditions_rename,ArithmeticOffsetEnvironmentSetup.conditions_rename,
 ArithmeticOffsetEnvironmentCoherenceSyntax.cover_rename,ArithmeticTypingOffsetSetup.conditions_rename;reflexivity. Qed.
Lemma start_ren K L P h r n E t s g:rename_formula g (start K L P h r n E t s)=start (kr g K) (lr g L) (pr g P) (rename_term g h) (rename_term g r) (rename_term g n)
 (rename_term g E) (rename_term g t) (rename_term g s).
Proof. unfold start,run;cbn [rename_formula];rewrite models_ren,ArithmeticTypingOffsetOrigin.type_scope_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma observed_ren K L r n E t d F y g:rename_formula g (observed K L r n E t d F y)=observed (kr g K) (lr g L) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g t) (rename_term g d) (rename_term g F) (rename_term g y).
Proof. unfold observed,run;cbn [rename_formula];rewrite ArithmeticOffsetEnvironmentSyntax.mapped_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Lemma observed_sub K L r n E t d F y g:subst_formula g (observed K L r n E t d F y)=observed (ks g K) (ls g L) (subst_term g r) (subst_term g n) (subst_term g E) (subst_term g t) (subst_term g d) (subst_term g F) (subst_term g y).
Proof. unfold observed,run,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite ArithmeticOffsetEnvironmentSyntax.mapped_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma point_ren K L P r n E t s d F y g:rename_formula g (point K L P r n E t s d F y)=point (kr g K) (lr g L) (pr g P) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g t) (rename_term g s) (rename_term g d) (rename_term g F) (rename_term g y).
Proof. unfold point;cbn [rename_formula];rewrite observed_ren,ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Lemma point_sub K L P r n E t s d F y g:subst_formula g (point K L P r n E t s d F y)=point (ks g K) (ls g L) (ps g P) (subst_term g r) (subst_term g n) (subst_term g E) (subst_term g t) (subst_term g s) (subst_term g d) (subst_term g F) (subst_term g y).
Proof. unfold point;cbn [subst_formula];rewrite observed_sub,ArithmeticTypingOffsetOrigin.offset_subst;reflexivity. Qed.
Lemma at_sub K L r n E t d g:subst_formula g (at_depth K L r n E t d)=at_depth (ks g K) (ls g L) (subst_term g r) (subst_term g n) (subst_term g E) (subst_term g t) (subst_term g d).
Proof. unfold at_depth;rewrite ArithmeticGroundHornSyntax.block_subst,observed_sub,ArithmeticHereditaryNaturalitySetup.up_parameters_subst,ArithmeticOffsetEnvironmentSetup.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_ren K L r n E t d g:rename_formula g (at_depth K L r n E t d)=at_depth (kr g K) (lr g L) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g t) (rename_term g d).
Proof. unfold at_depth;rewrite ArithmeticBoundedClauseSyntax.block_rename,observed_ren,ArithmeticHereditaryNaturalitySetup.up_parameters_rename,ArithmeticOffsetEnvironmentSetup.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma available_ren K L h r n E t g:rename_formula g (available K L h r n E t)=available (kr g K) (lr g L) (rename_term g h) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g t).
Proof. unfold available,BAll;cbn [rename_formula rename_term];rewrite at_ren,ArithmeticHereditaryNaturalitySetup.parameters_shift,ArithmeticOffsetEnvironmentSetup.parameters_shift,!rename_shift;reflexivity. Qed.
Lemma row_ren K L P h r n E t s d g:rename_formula g (row K L P h r n E t s d)=row (kr g K) (lr g L) (pr g P) (rename_term g h) (rename_term g r) (rename_term g n) (rename_term g E) (rename_term g t) (rename_term g s) (rename_term g d).
Proof. unfold row;cbn [rename_formula];rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,ArithmeticHereditaryNaturalitySetup.up_parameters_rename,ArithmeticOffsetEnvironmentSetup.up_parameters_rename,ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub K L P h r n E t s d g:subst_formula g (row K L P h r n E t s d)=row (ks g K) (ls g L) (ps g P) (subst_term g h) (subst_term g r) (subst_term g n) (subst_term g E) (subst_term g t) (subst_term g s) (subst_term g d).
Proof. unfold row;cbn [subst_formula];rewrite ArithmeticUniversalBlocks.block_subst,point_sub,ArithmeticHereditaryNaturalitySetup.up_parameters_subst,ArithmeticOffsetEnvironmentSetup.up_parameters_subst,ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_bounded K L P h r n E t s d:bounded (row K L P h r n E t s d).
Proof. apply bounded_imp;[constructor|apply alls_bounded,bounded_imp;[apply bounded_and;apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticCheckerFacts.fact_bounded]]. Qed.
Lemma property_inst K L P h r n E t s d:inst d (invariant K L P h r n E t s)=row K L P h r n E t s d.
Proof. unfold inst,invariant;rewrite row_sub,ArithmeticHereditaryNaturalitySetup.parameters_inst,ArithmeticOffsetEnvironmentSetup.parameters_inst,ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next K L P h r n E t s:subst_formula next_subst (invariant K L P h r n E t s)=row (kr Datatypes.S K) (lr Datatypes.S L) (pr Datatypes.S P)
 (shift_term h) (shift_term r) (shift_term n) (shift_term E) (shift_term t) (shift_term s) (Succ (Var 0)).
Proof. unfold invariant;rewrite row_sub,!ArithmeticOrderDeductions.next_shift. f_equal.
 - unfold ks,kr;rewrite ArithmeticHereditaryNaturalitySetup.map_parameters_compose;apply ArithmeticHereditaryNaturalitySetup.map_parameters_ext;intro x;apply ArithmeticOrderDeductions.next_shift.
 - unfold ls,lr;rewrite ArithmeticOffsetEnvironmentSetup.map_parameters_compose;apply ArithmeticOffsetEnvironmentSetup.map_parameters_ext;intro x;apply ArithmeticOrderDeductions.next_shift.
 - unfold ps,pr;rewrite ArithmeticTypingOffsetParameters.map_parameters_compose;apply ArithmeticTypingOffsetParameters.map_parameters_ext;intro x;apply ArithmeticOrderDeductions.next_shift.
Qed.
Definition use_row G K L P h r n E t s d F y (I:derives G (row K L P h r n E t s d)) (B:derives G (Le d h)) (O:derives G (observed K L r n E t d F y)):
 derives G (off P Zero d s y).
Proof.
 pose (v:=fun i=>match i with 0=>y|_=>F end).
 assert (BB:forall i,i<2->derives G (Le (v i) (box K L))).
 { intros [|[|i]] Hi;cbn [v];try lia.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;Add n d;F;t;y] 4 (and_right _ _ _ O))|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [d;E;F] 2 (and_left _ _ _ O))|apply ArithmeticDigitBounds.extend_left]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G (box K L) _ v BB (imp_elim _ _ _ I B)) as A.
 rewrite point_sub,ArithmeticHereditaryNaturalitySetup.parameters_assign,ArithmeticOffsetEnvironmentSetup.parameters_assign,ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up in A;
 cbn [subst_term] in A;exact (imp_elim _ _ _ A O).
Defined.
Definition previous G K L h r n E t d (H:derives G (available K L h r n E t)) (D:derives G (Le d h)):derives G (at_depth K L r n E t d).
Proof. pose proof (all_elim G _ d H) as X;unfold inst in X;cbn [subst_formula subst_term replace_zero] in X;rewrite at_sub,ArithmeticHereditaryNaturalitySetup.parameters_inst,ArithmeticOffsetEnvironmentSetup.parameters_inst,!instantiate_shift_term in X;exact (imp_elim _ _ _ X D). Defined.
Definition compare_one G K L P h r n E t s d H z (M:derives G (start K L P h r n E t s)) (I:derives G (row K L P h r n E t s d))
 (B:derives G (Le (Succ d) h)) (A:derives G (at_depth K L r n E t d)) (S:derives G (observed K L r n E t (Succ d) H z)):
 derives G (off P Zero (Succ d) s z).
Proof.
 pose (W:=box K L). pose proof (push 2 W G _ M) as PM;unfold raise in PM;rewrite start_ren in PM.
 pose proof (push 2 W G _ I) as PI;unfold raise in PI;rewrite row_ren in PI.
 pose proof (push 2 W G _ B) as PB;pose proof (push 2 W G _ S) as PY;unfold raise in PY;rewrite observed_ren in PY.
 eapply (eliminate 2 W);[|exact A];unfold raise;rewrite ArithmeticTypingOffsetOrigin.offset_rename.
 eapply (ArithmeticFusedFutureNaturality.step _ (ku 2 K) (lu 2 L) (pu 2 P) (up 2 r) (up 2 n) (up 2 d) (up 2 E) (Var 1) (up 2 H) (up 2 t) (up 2 s) (Var 0) (up 2 z));
 [apply under;get PM|eapply and_left;apply here|apply under;get PY|eapply and_right;apply here|apply under;get PY|apply under;get PM|
 eapply transitive;[apply under;exact PB|apply under;get PM]|eapply (use_row _ (ku 2 K) (lu 2 L) (pu 2 P) (up 2 h) (up 2 r) (up 2 n) (up 2 E) (up 2 t) (up 2 s) (up 2 d) (Var 1));
 [apply under;exact PI|apply under;apply ArithmeticCallBounds.forget_successor;exact PB|apply here]].
Defined.
Definition base G K L P h r n E t s (M:derives G (start K L P h r n E t s)):derives G (row K L P h r n E t s Zero).
Proof.
 pose proof (push 2 (box K L) (Le Zero h::G) _ (under _ _ _ M)) as PM;unfold raise in PM;rewrite start_ren in PM.
 apply imp_intro,introduce,imp_intro;eapply (ArithmeticFusedFutureNaturality.initial _ (ku 2 K) (lu 2 L) (pu 2 P) (up 2 r) (up 2 n) (up 2 E) (Var 1) (up 2 t) (up 2 s) (Var 0));
 [apply under;get PM|eapply and_left;apply here|apply under;get PM|eapply and_right;apply here|apply under;get PM].
Defined.
Definition advance G K L P h r n E t s d (M:derives G (start K L P h r n E t s)) (A:derives G (available K L h r n E t)) (I:derives G (row K L P h r n E t s d)):
 derives G (row K L P h r n E t s (Succ d)).
Proof.
 pose (C:=Le (Succ d) h::G). pose (W:=box K L).
 pose proof (push 2 W C _ (under _ _ _ M)) as PM;unfold raise in PM;rewrite start_ren in PM.
 pose proof (push 2 W C _ (under _ _ _ I)) as PI;unfold raise in PI;rewrite row_ren in PI.
 pose proof (push 2 W C _ (here G (Le (Succ d) h))) as PB.
 pose proof (push 2 W C _ (previous _ _ _ _ _ _ _ _ d (under _ _ _ A) (ArithmeticCallBounds.forget_successor C d h (here G _)))) as PA;unfold raise in PA;rewrite at_ren in PA.
 apply imp_intro,introduce,imp_intro;eapply (compare_one _ (ku 2 K) (lu 2 L) (pu 2 P) (up 2 h) (up 2 r) (up 2 n) (up 2 E) (up 2 t) (up 2 s) (up 2 d) (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PI|apply under;exact PB|apply under;exact PA|apply here].
Defined.
Definition all_depths G K L P h r n E t s (M:derives G (start K L P h r n E t s)) (A:derives G (available K L h r n E t)):
 derives G (All (invariant K L P h r n E t s)).
Proof. apply induct;[apply row_bounded|rewrite property_inst;apply base,M|].
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite start_ren in PM.
 pose proof (renaming _ _ Datatypes.S A) as PA;rewrite available_ren in PA.
 apply all_intro,imp_intro;rewrite property_next;eapply advance;[apply under;exact PM|apply under;exact PA|apply here]. Defined.
Definition compare_at G K L P h r n E t s d F y (M:derives G (start K L P h r n E t s)) (A:derives G (available K L h r n E t))
 (B:derives G (Le d h)) (O:derives G (observed K L r n E t d F y)):derives G (off P Zero d s y).
Proof. pose proof (all_elim G _ d (all_depths _ _ _ _ _ _ _ _ _ _ M A)) as I;rewrite property_inst in I;eapply use_row;[exact I|exact B|exact O]. Defined.
End ArithmeticFusedFutureInduction.
Print Assumptions ArithmeticFusedFutureInduction.all_depths.
Print Assumptions ArithmeticFusedFutureInduction.compare_at.
