(** A source codomain already typed at a sort needs one physical evaluation.
    The classifier returned by that evaluation is fixed by compact replacement. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable ArithmeticTypedEnvironmentSyntax ArithmeticFusedBinderAssembly
 ArithmeticHereditaryFunctionLeaves ArithmeticFusedOuterBinderInputs ArithmeticFusedFutureFrameEntries ArithmeticWorkerConstructionSetup
 ArithmeticFusedEnvironmentWidth ArithmeticFusedZeroFrameWitnesses ArithmeticArgumentPruning ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticTypedVariable ArithmeticBoundedClauseSyntax.
Module ArithmeticFusedOuterSourceSorted.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation srt:=(unary TSort).
Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced. Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Definition point K P n D E t c u:=And (rep K one n E t u)(sorted P n D u c).
Definition result K P n D E t c b:=ArithmeticBoundedQuantifierBlocks.exists_block 1 b
 (point (up_parameters 1 K)(up_parameters 1 P)(up 1 n)(up 1 D)(up 1 E)(up 1 t)(up 1 c)(Var 0)).
Lemma point_ren K P n D E t c u f:rename_formula f (point K P n D E t c u)=
 point (rename_parameters f K)(rename_parameters f P)(rn f n)(rn f D)(rn f E)(rn f t)(rn f c)(rn f u).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticOuterCodomainVariable.sorted_ren;reflexivity. Qed.
Lemma result_ren K P n D E t c b f:rename_formula f (result K P n D E t c b)=
 result (rename_parameters f K)(rename_parameters f P)(rn f n)(rn f D)(rn f E)(rn f t)(rn f c)(rn f b).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G K P n D E t c b u (room:derives G (Le u b))(p:derives G (point K P n D E t c u)):
 derives G (result K P n D E t c b).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>u));[intros;exact room|].
 unfold point,sorted,ArithmeticSelectedCodomainLeaves.sorted;cbn [subst_formula];
 rewrite ArithmeticTypedEnvironmentSyntax.replaced_subst,ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,
 ArithmeticTypedVariable.unary_subst,!parameters_assign,!ArithmeticLocalAssignments.assign_up;exact p.
Defined.
Definition collect G O s v g t c (model:derives G (conditions (K s)))
 (sourced:derives G (ArithmeticFusedOuterBinderInputs.result O s v g t (srt c))):
 derives G (result (K s)(interpretation s)(depth v)(context v)(env v)t c (ArithmeticFusedEnvironmentWidth.limit (bound s))).
Proof.
 eapply ArithmeticFusedOuterBinderInputs.open_result;[exact sourced|].
 intros J f move u V bu bv p;rewrite result_ren,interp_ren,ArithmeticFusedEnvironmentWidth.limit_ren.
 pose proof (move _ model) as high;rewrite conditions_rename in high.
 rewrite ArithmeticArgumentPruning.unary_rename in p.
 pose (row:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ p))).
 pose (formed:=and_left _ _ _ row).
 pose (ct:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ row))).
 pose (cl:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ row)))).
 pose (fixed:=symmetry _ _ _ (ArithmeticHereditaryFunctionLeaves.sort_value J (ArithmeticFusedBinderAssembly.worker (K (move_setup f s))) one
 (depth (move_frame f v))(env (move_frame f v))(rn f c) V (ArithmeticFusedBinderAssembly.functional _ _ high) cl)).
 eapply pack;[exact bu|apply and_intro;[exact ct|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ formed)))].
   repeat first [split|apply eq_reflexivity|exact fixed|exact tt].
 - exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ formed)))).
Defined.
End ArithmeticFusedOuterSourceSorted.
Print Assumptions ArithmeticFusedOuterSourceSorted.collect.
