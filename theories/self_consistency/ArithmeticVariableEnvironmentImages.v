(** Every accepted lookup from a consecutive-variable list has a non-lambda
    head. This uses the stored variable constructors directly; it needs no
    externally supplied numeral for the displaced index. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentViews ArithmeticVariableLookupSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftFresh ArithmeticFusedSpineImages ArithmeticEnvironmentLookupFunctionality.
Module ArithmeticVariableEnvironmentImages.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Local Abbreviation vars A L i E:=(ArithmeticVariableEnvironmentProgram.fact A (Succ L) i E).
Local Abbreviation get T W E j u:=(ArithmeticHereditaryFacts.fact T (Succ W) EnvGet [E;j;u]).
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation ext:=(binary GExtend).
Definition tail G B L R A i E u (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (H:derives G (vars A L i (ext E u))):derives G (vars A L (Succ i) E).
Proof.
 eapply (eliminate 1 L);[|exact (ArithmeticVariableEnvironmentViews.extension_view _ L R (Succ B) A (Succ L) i E u MA H)].
 unfold raise;rewrite ArithmeticVariableEnvironmentProgram.fact_rename;cbn [rename_term];eapply and_left;eapply and_right;apply here.
Defined.
Definition head G B L R A i E u (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (H:derives G (vars A L i (ext E u))):derives G (Not (lam u)).
Proof.
 eapply (eliminate 1 L);[|exact (ArithmeticVariableEnvironmentViews.extension_view _ L R (Succ B) A (Succ L) i E u MA H)].
 unfold raise,Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 eapply ArithmeticFusedSpineImages.transfer;[apply symmetry;eapply and_left;apply here|apply ArithmeticTypedLiftFresh.variable_not_lambda].
Defined.
Definition point W L A T E i j u:=Imp (vars A L i E) (Imp (get T W E j u) (Not (lam u))).
Definition at_code W L A T E:=alls 3 (Add W L) (point (up 3 W) (up 3 L) (up 3 A) (up 3 T) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition property W L A T:=at_code (shift_term W) (shift_term L) (shift_term A) (shift_term T) (Var 0).
Lemma point_ren W L A T E i j u f:rename_formula f (point W L A T E i j u)=point (rename_term f W) (rename_term f L)
 (rename_term f A) (rename_term f T) (rename_term f E) (rename_term f i) (rename_term f j) (rename_term f u).
Proof. unfold point,Not;cbn [rename_formula];rewrite ArithmeticVariableEnvironmentProgram.fact_rename,ArithmeticHereditaryFacts.fact_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity. Qed.
Lemma point_sub W L A T E i j u f:subst_formula f (point W L A T E i j u)=point (subst_term f W) (subst_term f L)
 (subst_term f A) (subst_term f T) (subst_term f E) (subst_term f i) (subst_term f j) (subst_term f u).
Proof. unfold point,Not,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite ArithmeticVariableEnvironmentProgram.fact_subst,ArithmeticCheckerFacts.fact_subst,ArithmeticTypedEnvironmentSyntax.lambda_subst;reflexivity. Qed.
Lemma at_ren W L A T E f:rename_formula f (at_code W L A T E)=at_code (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T) (rename_term f E).
Proof. unfold at_code;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_sub W L A T E f:subst_formula f (at_code W L A T E)=at_code (subst_term f W) (subst_term f L) (subst_term f A) (subst_term f T) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_bounded W L A T E:bounded (at_code W L A T E).
Proof. apply alls_bounded;unfold point,Not;repeat apply bounded_imp;first [apply ArithmeticVariableEnvironmentProgram.fact_bounded|apply ArithmeticHereditaryFacts.fact_bounded|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|constructor]. Qed.
Lemma property_inst W L A T E:inst E (property W L A T)=at_code W L A T E.
Proof. unfold inst,property;rewrite at_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma property_ren W L A T f:rename_formula (lift_rename f) (property W L A T)=property (rename_term f W) (rename_term f L) (rename_term f A) (rename_term f T).
Proof. unfold property;rewrite at_ren,!rename_shift;reflexivity. Qed.
Lemma past_property W L A T:past (property W L A T)=before (property (shift_term W) (shift_term L) (shift_term A) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_ren;reflexivity. Qed.
Definition use_at G W L A T E i j u (P:derives G (at_code W L A T E)) (V:derives G (vars A L i E)) (U:derives G (get T W E j u)):derives G (Not (lam u)).
Proof.
 pose (f:=fun z=>match z with 0=>u|1=>j|_=>i end).
 assert (B:forall z,z<3->derives G (Le (f z) (Add W L))).
 { intros [|[|[|z]]] H;try lia;unfold f.
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (slot EnvGet) [E;j;u] 2 U)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ (slot EnvGet) [E;j;u] 1 U)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Context [i;E] 0 V)|apply ArithmeticDigitBounds.extend_left]. }
 pose proof (ArithmeticUniversalBlocks.assigned 3 _ _ _ f B P) as D;rewrite point_sub,!ArithmeticLocalAssignments.assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ D V) U).
Defined.
Definition prior G W L A T E F (P:derives G (before (property W L A T) E)) (B:derives G (Le (Succ F) E)):derives G (at_code W L A T F).
Proof. pose proof (use_row _ _ _ _ P B) as H;rewrite property_inst in H;exact H. Defined.
Local Abbreviation clause:=ArithmeticEnvironmentLookupFunctionality.clause.
Local Abbreviation index:=ArithmeticEnvironmentLookupFunctionality.index.
Local Abbreviation output:=ArithmeticEnvironmentLookupFunctionality.output.
Local Abbreviation exact_head:=ArithmeticEnvironmentLookupFunctionality.head_exact.
Definition branch_case G step B W L R A T E i j u
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (P:derives G (before (property W L A T) E)) (V:derives G (vars A L i E)):
 branch (clause step) G W R (Succ B) T (Succ W) (query EnvGet [E;j;u]) (Not (lam u)).
Proof.
 unfold branch;set (k:=local_count (body (clause step))) in *.
 pose proof (push k W G _ MA) as PM;unfold raise in PM;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PM.
 pose proof (push k W G _ P) as PP;unfold raise in PP;rewrite before_rename,property_ren in PP.
 pose proof (push k W G _ V) as PV;unfold raise in PV;rewrite ArithmeticVariableEnvironmentProgram.fact_rename in PV.
 unfold raise,Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (clause step) R (Succ B) T (Succ W) (slot EnvGet) [ext (Var 0) (Var 1);index step;output step] [E;j;u] 0 (exact_head step) (here _ _)) as HE;
 pose proof (argument C (clause step) R (Succ B) T (Succ W) (slot EnvGet) [ext (Var 0) (Var 1);index step;output step] [E;j;u] 2 (exact_head step) (here _ _)) as HU;
 assert (VV:derives C (vars (up k A) (up k L) (up k i) (ext (Var 0) (Var 1)))) by
 (eapply ArithmeticFactTransport.transport;[|apply under;exact PV];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]]) end.
 cbn [nth] in HE,HU.
 eapply ArithmeticFusedSpineImages.transfer;[exact HU|].
 destruct step;cbn [clause index output] in *;unfold k in *;cbn [local_count] in *.
 - match goal with |-derives ?C _=>pose proof (recursive_premise C get_successor R (Succ B) T (Succ W) (query EnvGet [E;j;u])
   0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as GL end.
   eapply use_at;[eapply prior;[apply under;exact PP|eapply right_equality;[exact HE|apply ArithmeticBinaryConstructors.first_bound]]| |exact GL].
   eapply tail;[apply under;exact PM|exact VV].
 - eapply head;[apply under;exact PM|exact VV].
Defined.
Definition point_step G B W L R A T E i j u
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (P:derives G (before (property W L A T) E)) (V:derives G (vars A L i E)) (U:derives G (get T W E j u)):
 derives G (Not (lam u)).
Proof. eapply ArithmeticHereditaryFacts.cases;[|exact MT|exact U];split;[exact (branch_case G false B W L R A T E i j u MA P V)|split;[exact (branch_case G true B W L R A T E i j u MA P V)|exact tt]]. Defined.
Definition at_step G B W L R A T E
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W))) (P:derives G (before (property W L A T) E)):
 derives G (at_code W L A T E).
Proof.
 pose proof (push 3 (Add W L) G _ MA) as PM;unfold raise in PM;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PM.
 pose proof (push 3 (Add W L) G _ MT) as PT;unfold raise in PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
 pose proof (push 3 (Add W L) G _ P) as PP;unfold raise in PP;rewrite before_rename,property_ren in PP.
 apply introduce,imp_intro,imp_intro;eapply point_step;[relax PM|relax PT|relax PP|apply under,here|apply here].
Defined.
Definition all_entries G B W L R A T
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W))):derives G (All (property W L A T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MA) as PM;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|apply under;exact PT|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun F=>derives C F) _ _ (past_property W L A T)) end;apply here.
Defined.
Definition lookup G B W L R A T E i j u
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
 (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (V:derives G (vars A L i E)) (U:derives G (get T W E j u)):derives G (Not (lam u)).
Proof. pose proof (all_elim _ _ E (all_entries G B W L R A T MA MT)) as H;rewrite property_inst in H;exact (use_at _ _ _ _ _ _ _ _ _ H V U). Defined.
End ArithmeticVariableEnvironmentImages.
Print Assumptions ArithmeticVariableEnvironmentImages.lookup.
