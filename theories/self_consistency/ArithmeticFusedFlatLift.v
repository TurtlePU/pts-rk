(** Recover the real lifted environment from a completed binder replacement. Its code is at most the square of the flat environment, uniformly in the observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentShiftPolynomial ArithmeticPairSquaring ArithmeticFusedSpineHead ArithmeticFusedSpineReplay ArithmeticFusedSpineImages ArithmeticFusedSpineOrigin ArithmeticFusedSpineExtension ArithmeticFusedZeroVisibleBudget ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedSpineContinue ArithmeticFusedZeroFrameWitnesses ArithmeticUniformRawReplacement StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticCallSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTreeCodes ArithmeticBinaryConstructors ArithmeticHereditaryInversion ArithmeticHereditaryFunctionBinder ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFactTransport ArithmeticEnvironmentShiftFunctionality
 ArithmeticFusedZeroHead ArithmeticTypedLambdaBody ArithmeticSupportedLiftResult.
Module ArithmeticFusedFlatLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation tag:=ArithmeticHereditaryFunctionBinder.binder_tag.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation fresh:=(unary TVar Zero).
Local Abbreviation shifted:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation rn:=rename_term.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition lift K E:=BEx (sq E) (shifted (rename_parameters Datatypes.S K)(shift_term E)(Var 0)).
Lemma lift_ren K E g:rename_formula g (lift K E)=lift (rename_parameters g K)(rn g E).
Proof. unfold lift,BEx;cbn [rename_formula rename_term lift_rename];rewrite ArithmeticSupportedLiftResult.shifted_rename,parameters_shift,!ArithmeticFormulaActions.rename_shift;cbn [rename_term lift_rename];rewrite ?ArithmeticPairSquaring.square_rename;reflexivity. Qed.
Definition pack G K E F (M:derives G (conditions K)) (SH:derives G (shifted K E F)):derives G (lift K E).
Proof. eapply (ex_intro _ _ F);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite ArithmeticSupportedLiftResult.shifted_subst,parameters_inst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[|exact SH].
 eapply ArithmeticEnvironmentShiftPolynomial.bound;[exact (original_model _ _ M)|exact (worker_model _ _ M)|exact SH].
Qed.
Definition binder G P r n E a b x (M:derives G (conditions P)) (H:derives G (replaced P r n E (Lam a b) x)):derives G (lift P E).
Proof.
 pose (W:=worker_bound P);pose (R:=syntax_table P);pose (d:=Succ (syntax_bound P));pose (T:=worker_table P).
 pose proof (push 8 W G _ M) as pm;unfold raise in pm;rewrite conditions_rename in pm.
 pose proof (ArithmeticHereditaryInversion.replace_invert G (tag true) W R d T (Succ W) r n E (ArithmeticTreeCodes.pair_term a b) x (worker_model _ _ M) H) as z.
 rewrite ArithmeticHereditaryFunctionBinder.binder_cases in z;eapply ArithmeticRelativeHornCases.run;[|exact z];split;[|exact tt].
 unfold ArithmeticRelativeHornCases.branch;rewrite ArithmeticHereditaryFunctionBinder.binder_size;unfold raise;rewrite lift_ren.
 match goal with |-derives ?L _=>let op:=constr:(slot Replace) in let rule:=constr:(replace_binder (tag true)) in
 let ys:=constr:([r;n;E;Lam a b;x]) in let call:=constr:(query Replace ys) in
 let arg:=constr:(ArithmeticRelativeHornArguments.argument L rule R d T (Succ W) op [Var 0;Var 1;Var 2;Lam (Var 3) (Var 4);Lam (Var 5) (Var 6)] ys) in
 let pre:=constr:(ArithmeticRelativeHornArguments.recursive_premise L rule R d T (Succ W) call) in
 pose proof (arg 2 eq_refl (here _ _)) as ee;
 pose proof (pre 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as mapped end.
 rewrite ArithmeticHereditaryFunctionBinder.binder_size in ee,mapped.
 eapply (pack _ (up_parameters 8 P)(up 8 E)(Var 7));[apply under;exact pm|].
 eapply ArithmeticFactTransport.transport;[|exact mapped];split;[exact ee|split;[apply eq_reflexivity|exact tt]].
Qed.
Definition old G O K S w n k C E t A ann v U V (R:derives G (ArithmeticFusedSpineReplay.resources O K S w))
 (H:derives G (ArithmeticFusedSpineReplay.history O K S w n k C E t A (Lam ann v)(Pi U V))):derives G (lift K E).
Proof.
 pose proof (ArithmeticFusedSpineReplay.rebuild _ _ _ _ _ _ _ _ _ _ _ _ _ R H) as pair.
 assert (MK:derives G (conditions K)) by (pose proof (and_left _ _ _ R) as obs;get obs).
 assert (B:derives G (ArithmeticFusedZeroVisibleBudget.fields w n k E t A)) by (get H).
 assert (e:derives G (ArithmeticFusedSpineExtension.state K n k E)) by (get H).
 assert (D:derives G (ArithmeticFusedRankOneEnvironmentReplay.inputs K w n k E)) by (unfold ArithmeticFusedRankOneEnvironmentReplay.inputs;do 3 (apply and_intro;[first [get e|get B]|]);get B).
 pose proof (and_left _ _ _ pair) as rt.
 pose proof (ArithmeticFusedSpineHead.original G K K w k n E t ann v ltac:(get R) D ltac:(get H) rt) as lam.
 pose proof (push 2 t G _ rt) as rr;unfold raise in rr;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in rr.
 pose proof (push 2 t G _ MK) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 eapply (eliminate 2 t);[|exact lam];unfold raise;rewrite lift_ren.
 eapply (binder _ (up_parameters 2 K) Zero (up 2 n)(up 2 E)(Var 1)(Var 0)(Lam (up 2 ann)(up 2 v)));[apply under;exact mm|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact rr];repeat first [split|exact tt|apply eq_reflexivity|apply here].
Qed.
End ArithmeticFusedFlatLift.
Print Assumptions ArithmeticFusedFlatLift.old.
