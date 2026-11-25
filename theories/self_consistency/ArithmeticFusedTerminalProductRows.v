(** A compact product row exposes its two actual subcalls and the lifted
    environment. The two-sort instance fixes its output at every rank. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticFusedZeroFrameWitnesses ArithmeticHereditaryFunctionBinder ArithmeticHereditaryFunctionLeaves ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax ArithmeticFusedBinderAssembly.

Module ArithmeticFusedTerminalProductRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryInversion.ArithmeticHereditaryInversion ArithmeticHereditaryFunctionSetup.ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax.ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant.ArithmeticHereditaryFunctionInvariant.

Module N:=ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation replace:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation lifted:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation rn:=rename_term.
Definition children G P r n E a b v X (model:derives G (N.conditions P))
 (row:derives G (replace P r n E (pi a b) v))
 (next:forall J f,move G J f->forall F y z,
   derives J (replace (N.rename_parameters f P) (rn f r) (rn f n) (rn f E) (rn f a) y)->
   derives J (ArithmeticSupportedLiftResult.shifted (N.rename_parameters f P) (rn f E) F)->
   derives J (replace (N.rename_parameters f P) (rn f r) (Succ (rn f n)) (lifted F) (rn f b) z)->
   derives J (Eq (pi y z) (rn f v))->derives J (rename_formula f X)):derives G X.
Proof.
 pose (S0:=N.syntax_table P). pose (sb0:=N.syntax_bound P). pose (T0:=N.worker_table P). pose (w:=N.worker_bound P).
 pose proof (replace_invert G TPi _ _ _ _ _ r n E (pair_term a b) v (N.worker_model _ _ model) row) as options.
 eapply run;[|exact options];split;[|exact tt].
 unfold branch;rewrite ArithmeticHereditaryFunctionBinder.binder_size;unfold raise.
 match goal with |-derives ?C _=>
    pose proof (argument C (replace_binder TPi) S0 (Succ sb0) T0 (Succ w) (slot Replace)
      [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [r;n;E;binary TPi a b;v] 0 eq_refl (here _ _)) as ER;
    pose proof (argument C (replace_binder TPi) S0 (Succ sb0) T0 (Succ w) (slot Replace)
      [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [r;n;E;binary TPi a b;v] 1 eq_refl (here _ _)) as EN;
    pose proof (argument C (replace_binder TPi) S0 (Succ sb0) T0 (Succ w) (slot Replace)
      [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [r;n;E;binary TPi a b;v] 2 eq_refl (here _ _)) as EE;
    pose proof (argument C (replace_binder TPi) S0 (Succ sb0) T0 (Succ w) (slot Replace)
      [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [r;n;E;binary TPi a b;v] 3 eq_refl (here _ _)) as ET;
    pose proof (argument C (replace_binder TPi) S0 (Succ sb0) T0 (Succ w) (slot Replace)
      [Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [r;n;E;binary TPi a b;v] 4 eq_refl (here _ _)) as EV;
    pose proof (recursive_premise C (replace_binder TPi) S0 (Succ sb0) T0 (Succ w)
      (query Replace [r;n;E;binary TPi a b;v]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as RA;
    pose proof (recursive_premise C (replace_binder TPi) S0 (Succ sb0) T0 (Succ w)
      (query Replace [r;n;E;binary TPi a b;v]) 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as RS;
    pose proof (recursive_premise C (replace_binder TPi) S0 (Succ sb0) T0 (Succ w)
      (query Replace [r;n;E;binary TPi a b;v]) 2 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as RB end.
  rewrite ArithmeticHereditaryFunctionBinder.binder_size in ER,EN,EE,ET,EV,RA,RS,RB;cbn [nth] in ER,EN,EE,ET,EV.
  unfold up in ET;rewrite binary_rename in ET.
  pose proof (binary_first _ _ _ _ _ _ ET) as EA;pose proof (binary_second _ _ _ _ _ _ ET) as EB.

 eapply (next _ (fun j=>8+j) (ArithmeticFusedZeroFrameWitnesses.raised 8 w G _) (Var 7) (Var 5) (Var 6)).
 - eapply transport;[|exact RA];split;[exact ER|split;[exact EN|split;[exact EE|split;[exact EA|split;[apply eq_reflexivity|exact tt]]]]].
 - eapply transport;[|exact RS];split;[exact EE|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|exact RB];split;[exact ER|split;[apply successor;exact EN|split;[apply eq_reflexivity|split;[exact EB|split;[apply eq_reflexivity|exact tt]]]]].
 - exact EV.
Defined.
Definition sorts G P r n E a b v (model:derives G (N.conditions P))
 (row:derives G (replace P r n E (pi (sort a) (sort b)) v)):derives G (Eq (pi (sort a) (sort b)) v).
Proof.
 eapply (children G P r n E (sort a) (sort b) v _ model row);intros J f mv F y z ry sh rz eqv.
 pose proof (mv _ model) as mm;rewrite N.conditions_rename in mm.
 change (derives J (Eq (rn f (pi (sort a) (sort b))) (rn f v))).
 rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in *.
 eapply transitivity;[apply binary_equal|exact eqv].
 - exact (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (N.rename_parameters f P)) _ _ _ _ _
     (ArithmeticFusedBinderAssembly.functional _ _ mm) ry).
 - exact (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker (N.rename_parameters f P)) _ _ _ _ _
     (ArithmeticFusedBinderAssembly.functional _ _ mm) rz).
Defined.
End ArithmeticFusedTerminalProductRows.
Print Assumptions ArithmeticFusedTerminalProductRows.children.
Print Assumptions ArithmeticFusedTerminalProductRows.sorts.
