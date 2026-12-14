(** Identity entries and zero-degree beta arguments cannot expose a lambda.
    This bounded property is preserved when an argument is added to a
    simultaneous environment at the same target depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticCallBounds ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFactTransport ArithmeticTypedShiftLambda ArithmeticTypedLiftFresh ArithmeticBinaryConstructors ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticEnvironmentLookupFunctionality ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceOperations ArithmeticHereditaryCarrier
 ArithmeticNaturalTotality ArithmeticVariableListBounds ArithmeticTypedEnvironment ArithmeticNumericEnvelopes.
Module ArithmeticFusedSpineImages.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation Ext:=(binary GExtend).
Definition point K k E i x:=Imp (Le (Succ i) k) (Imp (get K E i x) (Not (lambda x))).
Definition images K k E:=alls 2 (worker_bound K) (point (up_parameters 2 K) (up 2 k) (up 2 E) (Var 1) (Var 0)).
Lemma point_ren K k E i x g:rename_formula g (point K k E i x)=point (rename_parameters g K) (rename_term g k) (rename_term g E) (rename_term g i) (rename_term g x).
Proof. unfold point,Not;cbn [rename_formula rename_term];rewrite get_rename,lambda_rename;reflexivity. Qed.
Lemma point_sub K k E i x g:subst_formula g (point K k E i x)=point (subst_parameters g K) (subst_term g k) (subst_term g E) (subst_term g i) (subst_term g x).
Proof. unfold point,Not;cbn [subst_formula subst_term];rewrite get_subst,lambda_subst;reflexivity. Qed.
Lemma images_ren K k E g:rename_formula g (images K k E)=images (rename_parameters g K) (rename_term g k) (rename_term g E).
Proof. unfold images;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma images_bounded K k E:bounded (images K k E).
Proof. apply alls_bounded,bounded_imp;[constructor|apply bounded_imp;[apply get_bounded|apply bounded_imp;[apply lambda_bounded|constructor]]]. Qed.
Lemma images_sub K k E f:subst_formula f (images K k E)=images (subst_parameters f K) (subst_term f k) (subst_term f E).
Proof. unfold images;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,
 !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition use G K k E i x (HH:derives G (images K k E)) (HI:derives G (Le (Succ i) k)) (HL:derives G (get K E i x)):derives G (Not (lambda x)).
Proof.
 pose (a:=fun z=>match z with 0=>x|_=>i end). assert (B:forall z,z<2->derives G (Le (a z) (worker_bound K))).
 { intros [|[|z]] H;try lia;apply ArithmeticDiscreteOrder.reflects;
 [exact (ArithmeticCheckerFacts.field_bound G _ _ (slot EnvGet) [E;i;x] 2 HL)|exact (ArithmeticCheckerFacts.field_bound G _ _ (slot EnvGet) [E;i;x] 1 HL)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G (worker_bound K) _ a B HH) as V;rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in V.
 exact (imp_elim _ _ _ (imp_elim _ _ _ V HI) HL).
Defined.
Definition transfer G u v (E:derives G (Eq u v)) (H:derives G (Not (lambda u))):derives G (Not (lambda v)).
Proof. apply imp_intro;eapply imp_elim;[apply under;exact H|eapply ArithmeticTypedShiftLambda.shape_equal;[apply under,symmetry;exact E|apply here]]. Defined.
Definition added G K k E u i x (MK:derives G (conditions K)) (HH:derives G (images K k E)) (U:derives G (Not (lambda u)))
 (BI:derives G (Le (Succ i) (Succ k))) (X:derives G (get K (Ext E u) i x)):derives G (Not (lambda x)).
Proof.
 pose (W:=worker_bound K);pose (R:=syntax_table K);pose (d:=Succ (syntax_bound K));pose (T:=worker_table K).
 eapply ArithmeticHereditaryFacts.cases;[|exact (worker_model _ _ MK)|exact X];split;[|split;[|exact tt]].
 - pose proof (push 2 W G _ U) as PU;unfold raise,Not in PU;cbn [rename_formula] in PU;rewrite lambda_rename in PU.
   unfold ArithmeticRelativeHornCases.branch,raise,Not;cbn [rename_formula];rewrite lambda_rename.
   match goal with |-derives ?J _=>let args:=constr:(ArithmeticRelativeHornArguments.argument J get_zero R d T (Succ W) (slot EnvGet)
   [Ext (Var 0) (Var 1);Zero;Var 1] [Ext E u;i;x]) in
   pose proof (args 0 eq_refl (here _ _)) as e;pose proof (args 2 eq_refl (here _ _)) as z end.
   cbn [nth] in e;unfold up in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
   eapply transfer;[eapply transitivity;[apply symmetry;eapply ArithmeticBinaryConstructors.binary_second;exact e|exact z]|apply under;exact PU].
 - pose proof (push 4 W G _ HH) as PH;unfold raise in PH;rewrite images_ren in PH.
   pose proof (push 4 W G _ BI) as PB;unfold raise in PB;cbn [rename_formula rename_term] in PB.
   unfold ArithmeticRelativeHornCases.branch,raise,Not;cbn [rename_formula];rewrite lambda_rename.
   match goal with |-derives ?J _=>let ys:=constr:([Ext E u;i;x]) in let args:=constr:(ArithmeticRelativeHornArguments.argument J get_successor R d T (Succ W) (slot EnvGet)
   [Ext (Var 0) (Var 1);Succ (Var 2);Var 3] ys) in
   pose proof (args 0 eq_refl (here _ _)) as e;pose proof (args 1 eq_refl (here _ _)) as j;pose proof (args 2 eq_refl (here _ _)) as v;
   pose proof (ArithmeticRelativeHornArguments.recursive_premise J get_successor R d T (Succ W) (query EnvGet ys) 0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as old end.
   cbn [nth] in e;unfold up in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
   eapply transfer;[exact v|eapply (use _ (up_parameters 4 K) (up 4 k) (up 4 E) (Var 2));[apply under;exact PH| |]].
   + eapply left_equality;[apply symmetry;exact j|apply ArithmeticDiscreteOrder.reflects;apply under;exact PB].
   + eapply ArithmeticFactTransport.transport;[|exact old];split;[eapply ArithmeticBinaryConstructors.binary_first;exact e|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition append G K k E u (MK:derives G (conditions K)) (HH:derives G (images K k E)) (U:derives G (Not (lambda u))):derives G (images K (Succ k) (Ext E u)).
Proof.
 pose (W:=worker_bound K).
 pose proof (push 2 W G _ MK) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 W G _ HH) as PH;unfold raise in PH;rewrite images_ren in PH.
 pose proof (push 2 W G _ U) as PU;unfold raise,Not in PU;cbn [rename_formula] in PU;rewrite lambda_rename in PU.
 apply introduce,imp_intro,imp_intro;eapply (added _ (up_parameters 2 K) (up 2 k) (up 2 E) (up 2 u));[relax PM|relax PH|relax PU|apply under,here|apply here].
Defined.
Definition identity_point G I K n E i v (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) (MK:derives G (conditions K))
 (CS:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (syntax_bound K))) (CW:derives G (Le (ArithmeticIdentityReplaceSetup.worker_bound I) (worker_bound K)))
 (BN:derives G (Le n (ArithmeticIdentityReplaceSetup.normal_bound I))) (F:derives G (ArithmeticIdentityReplaceSyntax.identity I n E))
 (BI:derives G (Le (Succ i) n)) (V:derives G (get K E i v)):derives G (Not (lambda v)).
Proof.
 pose proof (renaming _ _ Datatypes.S MI) as PM;rewrite ArithmeticIdentityReplaceSetup.conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S MK) as PK;rewrite conditions_rename in PK.
 pose proof (renaming _ _ Datatypes.S CS) as PS;pose proof (renaming _ _ Datatypes.S CW) as PW;pose proof (renaming _ _ Datatypes.S BN) as PB.
 pose proof (renaming _ _ Datatypes.S F) as PF;rewrite ArithmeticIdentityReplaceSyntax.identity_rename in PF.
 pose proof (renaming _ _ Datatypes.S BI) as PI;pose proof (renaming _ _ Datatypes.S V) as PV;rewrite get_rename in PV.
 eapply ex_elim;[eapply (ArithmeticNaturalTotality.natural_total G _ (ArithmeticIdentityReplaceSetup.syntax_table I) i);
 [exact (ArithmeticIdentityReplaceSetup.original_model _ _ MI)|eapply transitive;[eapply ArithmeticVariableListBounds.numeric_capacity;eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact BI|exact BN]|exact (ArithmeticIdentityReplaceSetup.identity_capacity _ _ MI)]]|].
 unfold shift_formula,Not;cbn [rename_formula];rewrite lambda_rename.
 pose (I':=ArithmeticIdentityReplaceSetup.rename_parameters Datatypes.S I);pose (K':=rename_parameters Datatypes.S K).
 eapply transfer with (u:=unary TVar (Var 0));[|apply ArithmeticTypedLiftFresh.variable_not_lambda].
 eapply (ArithmeticEnvironmentLookupFunctionality.lookup_unique _ (worker_bound K') (syntax_table K') (Succ (syntax_bound K')) (worker_table K') (shift_term E) (shift_term i));
 [exact (worker_model _ _ (under _ _ _ PK))| |apply under;exact PV].
 eapply (ArithmeticHereditaryCarrier.two_model_fact _ (ArithmeticIdentityReplaceSetup.worker_bound I') (worker_bound K') (ArithmeticIdentityReplaceSetup.syntax_bound I') (syntax_bound K')
 (ArithmeticIdentityReplaceSetup.syntax_table I') (syntax_table K') (ArithmeticIdentityReplaceSetup.worker_table I') (worker_table K') EnvGet).
 - apply under;exact PW.
 - apply under;exact PS.
 - exact (ArithmeticIdentityReplaceSetup.original_model _ _ (under _ _ _ PM)).
 - exact (original_model _ _ (under _ _ _ PK)).
 - exact (ArithmeticIdentityReplaceSetup.worker_model _ _ (under _ _ _ PM)).
 - exact (worker_model _ _ (under _ _ _ PK)).
 - eapply (ArithmeticIdentityReplaceOperations.lookup _ I' (shift_term n));[relax PM|relax PB|relax PF|eapply and_right;eapply and_right;apply here|relax PI].
Defined.
Definition identity G I K n E (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I)) (MK:derives G (conditions K))
 (CS:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (syntax_bound K))) (CW:derives G (Le (ArithmeticIdentityReplaceSetup.worker_bound I) (worker_bound K)))
 (BN:derives G (Le n (ArithmeticIdentityReplaceSetup.normal_bound I))) (F:derives G (ArithmeticIdentityReplaceSyntax.identity I n E)):derives G (images K n E).
Proof.
 pose (W:=worker_bound K).
 pose proof (push 2 W G _ MI) as PM;unfold raise in PM;rewrite ArithmeticIdentityReplaceSetup.conditions_rename in PM.
 pose proof (push 2 W G _ MK) as PK;unfold raise in PK;rewrite conditions_rename in PK.
 pose proof (push 2 W G _ CS) as PS;pose proof (push 2 W G _ CW) as PW;pose proof (push 2 W G _ BN) as PB.
 pose proof (push 2 W G _ F) as PF;unfold raise in PF;rewrite ArithmeticIdentityReplaceSyntax.identity_rename in PF.
 apply introduce,imp_intro,imp_intro;eapply (identity_point _ (ArithmeticIdentityReplaceSetup.up_parameters 2 I) (up_parameters 2 K) (up 2 n) (up 2 E));
 [relax PM|relax PK|relax PS|relax PW|relax PB|relax PF|apply under,here|apply here].
Defined.
End ArithmeticFusedSpineImages.
Print Assumptions ArithmeticFusedSpineImages.identity.
Print Assumptions ArithmeticFusedSpineImages.append.
