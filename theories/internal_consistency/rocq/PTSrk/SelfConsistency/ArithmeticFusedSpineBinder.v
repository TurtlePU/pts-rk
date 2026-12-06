(** The actual retained lambda and product share the very same lifted
    environment. Extract the previous body/codomain replacement facts from
    their parent worker calls, at any operational grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticCallSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTreeCodes ArithmeticBinaryConstructors ArithmeticHereditaryInversion ArithmeticHereditaryFunctionBinder ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFactTransport ArithmeticEnvironmentShiftFunctionality
 ArithmeticFusedZeroHead ArithmeticTypedLambdaBody ArithmeticSupportedLiftResult.
Module ArithmeticFusedSpineBinder.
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
Definition parts P r n E F a b A B:=And (replaced P r n E a A) (replaced P r (Succ n) (Ext F fresh) b B).
Lemma parts_ren P r n E F a b A B g:rename_formula g (parts P r n E F a b A B)=parts (rename_parameters g P) (rename_term g r) (rename_term g n)
 (rename_term g E) (rename_term g F) (rename_term g a) (rename_term g b) (rename_term g A) (rename_term g B).
Proof. unfold parts;cbn [rename_formula];rewrite !replaced_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
(** The annotation child needs no independently supplied shifted environment. *)
Definition annotation G P lam r n E a b A B (M:derives G (conditions P))
 (H:derives G (replaced P r n E (binary (tag lam) a b) (binary (tag lam) A B))):
 derives G (replaced P r n E a A).
Proof.
 pose (W:=worker_bound P);pose (R:=syntax_table P);pose (d:=Succ (syntax_bound P));pose (T:=worker_table P).
 pose proof (ArithmeticHereditaryInversion.replace_invert G (tag lam) W R d T (Succ W) r n E
 (ArithmeticTreeCodes.pair_term a b) (binary (tag lam) A B) (worker_model _ _ M) H) as V.
 rewrite ArithmeticHereditaryFunctionBinder.binder_cases in V;eapply ArithmeticRelativeHornCases.run;[|exact V];split;[|exact tt].
 unfold ArithmeticRelativeHornCases.branch;rewrite ArithmeticHereditaryFunctionBinder.binder_size;unfold raise;rewrite replaced_rename.
 match goal with |-derives ?L _=>let op:=constr:(slot Replace) in let rule:=constr:(replace_binder (tag lam)) in
 let ys:=constr:([r;n;E;binary (tag lam) a b;binary (tag lam) A B]) in let call:=constr:(query Replace ys) in
 let arg:=constr:(ArithmeticRelativeHornArguments.argument L rule R d T (Succ W) op
 [Var 0;Var 1;Var 2;binary (tag lam) (Var 3) (Var 4);binary (tag lam) (Var 5) (Var 6)] ys) in
 pose proof (arg 0 eq_refl (here _ _)) as er;pose proof (arg 1 eq_refl (here _ _)) as en;pose proof (arg 2 eq_refl (here _ _)) as ee;
 pose proof (arg 3 eq_refl (here _ _)) as eb;pose proof (arg 4 eq_refl (here _ _)) as eB;
 pose proof (ArithmeticRelativeHornArguments.recursive_premise L rule R d T (Succ W) call 0 op
 [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as left end.
 rewrite ArithmeticHereditaryFunctionBinder.binder_size in er,en,ee,eb,eB,left.
 cbn [nth] in eb,eB;unfold up in eb,eB;rewrite ArithmeticBinaryConstructors.binary_rename in eb,eB.
 eapply ArithmeticFactTransport.transport;[|exact left];split;[exact er|split;[exact en|split;[exact ee|split;
 [eapply ArithmeticBinaryConstructors.binary_first;exact eb|split;[eapply ArithmeticBinaryConstructors.binary_first;exact eB|exact tt]]]]].
Defined.
Definition children G P lam r n E F a b A B (M:derives G (conditions P)) (SH:derives G (shifted P E F))
 (H:derives G (replaced P r n E (binary (tag lam) a b) (binary (tag lam) A B))):derives G (parts P r n E F a b A B).
Proof.
 pose (W:=worker_bound P);pose (R:=syntax_table P);pose (d:=Succ (syntax_bound P));pose (T:=worker_table P).
 pose proof (push 8 W G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 8 W G _ SH) as PS;unfold raise in PS;rewrite ArithmeticSupportedLiftResult.shifted_rename in PS.
 pose proof (ArithmeticHereditaryInversion.replace_invert G (tag lam) W R d T (Succ W) r n E (ArithmeticTreeCodes.pair_term a b) (binary (tag lam) A B) (worker_model _ _ M) H) as V.
 rewrite ArithmeticHereditaryFunctionBinder.binder_cases in V;eapply ArithmeticRelativeHornCases.run;[|exact V];split;[|exact tt].
 unfold ArithmeticRelativeHornCases.branch;rewrite ArithmeticHereditaryFunctionBinder.binder_size;unfold raise;rewrite parts_ren.
 match goal with |-derives ?L _=>let op:=constr:(slot Replace) in let rule:=constr:(replace_binder (tag lam)) in
 let ys:=constr:([r;n;E;binary (tag lam) a b;binary (tag lam) A B]) in let call:=constr:(query Replace ys) in
 let arg:=constr:(ArithmeticRelativeHornArguments.argument L rule R d T (Succ W) op [Var 0;Var 1;Var 2;binary (tag lam) (Var 3) (Var 4);binary (tag lam) (Var 5) (Var 6)] ys) in
 let pre:=constr:(ArithmeticRelativeHornArguments.recursive_premise L rule R d T (Succ W) call) in
 pose proof (arg 0 eq_refl (here _ _)) as er;pose proof (arg 1 eq_refl (here _ _)) as en;pose proof (arg 2 eq_refl (here _ _)) as ee;
 pose proof (arg 3 eq_refl (here _ _)) as eb;pose proof (arg 4 eq_refl (here _ _)) as eB;
 pose proof (pre 0 op [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as left;
 pose proof (pre 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as moved;
 pose proof (pre 2 op [Var 0;Succ (Var 1);Ext (Var 7) fresh;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as right end.
 rewrite ArithmeticHereditaryFunctionBinder.binder_size in er,en,ee,eb,eB,left,moved,right.
 cbn [nth] in eb,eB;unfold up in eb,eB;rewrite ArithmeticBinaryConstructors.binary_rename in eb,eB.
 match goal with |-derives ?L _=>assert (map':derives L (shifted (up_parameters 8 P) (up 8 E) (Var 7))) by
 (eapply ArithmeticFactTransport.transport;[|exact moved];split;[exact ee|split;[apply eq_reflexivity|exact tt]]);
 pose proof (ArithmeticEnvironmentShiftFunctionality.shift_unique L _ _ _ _ (up 8 E) (Var 7) (up 8 F)
 (original_model L (up_parameters 8 P) (under _ _ _ PM)) (worker_model L (up_parameters 8 P) (under _ _ _ PM)) map' (under _ _ _ PS)) as ef end.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact left];split;[exact er|split;[exact en|split;[exact ee|split;[eapply ArithmeticBinaryConstructors.binary_first;exact eb|split;[eapply ArithmeticBinaryConstructors.binary_first;exact eB|exact tt]]]]].
 - eapply ArithmeticFactTransport.transport;[|exact right];split;[exact er|split;[apply successor;exact en|split;[apply ArithmeticBinaryConstructors.binary_equal;[exact ef|apply eq_reflexivity]|split;[eapply ArithmeticBinaryConstructors.binary_second;exact eb|split;[eapply ArithmeticBinaryConstructors.binary_second;exact eB|exact tt]]]]].
Defined.
Definition retained G O P r k C n E F a b c A B U V (MO:derives G (conditions O)) (MP:derives G (conditions P)) (SH:derives G (shifted P E F))
 (TY:derives G (typing O k C (Lam a b) (Pi a c))) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k (Lam a b)))
 (RB:derives G (replaced P r n E (Lam a b) (Lam A B))) (RC:derives G (replaced P r n E (Pi a c) (Pi U V))):
 derives G (And (typing O (Succ k) (Ext C a) b c) (And (ArithmeticHereditaryNormalSyntax.normal O (Succ k) b)
 (And (replaced P r n E a U) (And (replaced P r (Succ n) (Ext F fresh) b B) (replaced P r (Succ n) (Ext F fresh) c V))))).
Proof.
 pose proof (ArithmeticFusedZeroHead.children _ O ArithmeticBinaryConstructors.LamNode k a b MO NF) as sons.
 pose proof (ArithmeticTypedLambdaBody.body _ _ _ _ _ k C a b a c (normal_model _ _ MO) (and_left _ _ _ sons) TY) as BT.
 pose proof (children G P true r n E F a b A B MP SH RB) as PB.
 pose proof (children G P false r n E F a c U V MP SH RC) as PC.
 apply and_intro;[eapply and_right;exact BT|apply and_intro;[eapply and_right;exact sons|apply and_intro;[eapply and_left;exact PC|apply and_intro;[eapply and_right;exact PB|eapply and_right;exact PC]]]].
Defined.
End ArithmeticFusedSpineBinder.
Print Assumptions ArithmeticFusedSpineBinder.retained.
Print Assumptions ArithmeticFusedSpineBinder.annotation.
