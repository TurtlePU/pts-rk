(** Recover all operands of a named replacement in the same terminal worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticFusedFramedApplicationScene ArithmeticFusedFramedApplicationInputs ArithmeticFusedFramedApplicationNames ArithmeticFusedFramedApplicationTargets
 ArithmeticFusedZeroStructuralInputs ArithmeticFusedFramedRows ArithmeticFusedIndexedProductOutput ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedZeroFrameLeaves ArithmeticFusedSpineBinder ArithmeticFusedIndexedFormationChildren ArithmeticFusedIndexedApplicationRows
 ArithmeticFusedTerminalOperands ArithmeticFusedIndexedReserve.
Module ArithmeticFusedFramedApplicationOutput.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation rn:=rename_term.
Local Abbreviation result:=ArithmeticFusedIndexedProductOutput.result.
Local Abbreviation resren:=ArithmeticFusedIndexedProductOutput.result_ren.
Local Abbreviation row F0 v t u:=(replaced (ArithmeticFusedFramedRows.F.terminal F0) Zero (v 12) (v 14) t u).
Local Ltac moved mv h name:=pose proof (mv _ h) as name;rewrite replaced_rename in name;try rewrite !ArithmeticBinaryConstructors.binary_rename in name.
Definition named G PF F0 p v f e d h y Fh U V X Z (s:ArithmeticFusedFramedApplicationScene.scene G PF F0 p v f e d h)
 (left:derives G (Eq h (Add (Succ Zero) y))) (rf:derives G (row F0 v (f 4) Fh)) (ru:derives G (row F0 v (f 5) U))
 (rt:derives G (row F0 v (f 6) V)) (rp:derives G (row F0 v (pi (f 2) (f 3)) (pi X Z))):
 derives G (result p e d (v 12) (v 13) (app Fh U) V).
Proof.
 pose (C:=ArithmeticFusedFramedApplicationScene.original s). pose (mh:=ArithmeticFusedZeroStructuralInputs.fixed C ArithmeticFusedZeroFrameLeaves.terminal_model).
 pose (ann:=ArithmeticFusedSpineBinder.annotation G (ArithmeticFusedFramedRows.F.terminal F0) false Zero (v 12) (v 14) (f 2) (f 3) X Z mh rp).
 eapply (ArithmeticFusedZeroFrameWitnesses.frame G F0 (f 0) (f 1) (f 2) (v 12) (v 13) (v 14) X);[exact (ArithmeticFusedIndexedFormationChildren.choose G F0 v ArithmeticFusedZeroStructuralInputs.Application f X C ann)|].
 intros J z mv coords bounds child. rewrite resren,ArithmeticBinaryConstructors.binary_rename.
 pose (s1:=ArithmeticFusedFramedApplicationScene.carry _ _ _ _ _ _ _ _ _ _ _ mv s). pose (in1:=ArithmeticFusedFramedApplicationScene.earlier s1).
 moved mv rf fr. moved mv ru ur. moved mv rt tr. moved mv rp pr.
 pose proof (ArithmeticFusedFramedApplicationTargets.operands J (ArithmeticFusedFramedRows.F.rename_family z F0) (ArithmeticFusedZeroStructuralInputs.pmap z v) (ArithmeticFusedZeroStructuralInputs.pmap z f) _ _ _ _ _ (ArithmeticFusedFramedApplicationScene.original s1) fr ur tr pr) as types.
 exact (ArithmeticFusedIndexedApplicationRows.row J (ArithmeticFusedFramedRows.R.F.ren z PF) (ArithmeticFusedFramedRows.F.rename_family z F0) (ArithmeticFusedFramedRows.R.map (rn z) p)
 (ArithmeticFusedZeroStructuralInputs.pmap z v) coords (ArithmeticFusedZeroStructuralInputs.pmap z f) (rn z X) (rn z Z) (rn z Fh) (rn z U) (rn z V) (rn z e) (rn z d) (rn z h) (rn z y)
 (ArithmeticFusedFramedApplicationInputs.dispatch in1) (ArithmeticFusedFramedApplicationInputs.resources in1) (ArithmeticFusedFramedApplicationScene.original s1) bounds child pr fr ur tr
 (and_left _ _ _ (and_left _ _ _ types)) (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ types)))
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ types))) (ArithmeticFusedFramedApplicationInputs.argument_type in1)
 (ArithmeticFusedFramedApplicationInputs.domain in1) (ArithmeticFusedFramedApplicationInputs.codomain in1) (ArithmeticFusedFramedApplicationInputs.head in1) (ArithmeticFusedFramedApplicationInputs.argument in1) (ArithmeticFusedFramedApplicationInputs.computed in1)
 (ArithmeticFusedFramedApplicationScene.replay s1) (ArithmeticFusedFramedApplicationInputs.depth in1) (ArithmeticFusedFramedApplicationScene.paid s1) (ArithmeticFusedFramedApplicationScene.span s1) (mv _ left) (ArithmeticFusedFramedApplicationScene.lookup s1) (ArithmeticFusedFramedApplicationScene.slots s1)).
Defined.
Definition at_operands G PF F0 p v f e d h y Fh U V (s:ArithmeticFusedFramedApplicationScene.scene G PF F0 p v f e d h)
 (left:derives G (Eq h (Add (Succ Zero) y))) (rf:derives G (row F0 v (f 4) Fh))
 (ru:derives G (row F0 v (f 5) U)) (rt:derives G (row F0 v (f 6) V)):
 derives G (result p e d (v 12) (v 13) (app Fh U) V).
Proof.
 pose (C:=ArithmeticFusedFramedApplicationScene.original s).
 eapply (ArithmeticFusedFramedApplicationNames.product G F0 v (f 0) (f 1) (f 4) (f 2) (f 3));
 [exact (ArithmeticFusedZeroStructuralInputs.fixed C ArithmeticFusedZeroFrameLeaves.terminal_model)|exact (ArithmeticFusedFramedApplicationTargets.function G F0 v f C)|].
 intros J z mv X Z pr;rewrite resren,ArithmeticBinaryConstructors.binary_rename.
 moved mv rf fr. moved mv ru ur. moved mv rt tr.
 exact (named J (ArithmeticFusedFramedRows.R.F.ren z PF) (ArithmeticFusedFramedRows.F.rename_family z F0) (ArithmeticFusedFramedRows.R.map (rn z) p) (ArithmeticFusedZeroStructuralInputs.pmap z v) (ArithmeticFusedZeroStructuralInputs.pmap z f)
 (rn z e) (rn z d) (rn z h) (rn z y) (rn z Fh) (rn z U) (rn z V) X Z (ArithmeticFusedFramedApplicationScene.carry _ _ _ _ _ _ _ _ _ _ _ mv s) (mv _ left) fr ur tr pr).
Defined.
Definition actual G PF F0 p v f e d h t V (s:ArithmeticFusedFramedApplicationScene.scene G PF F0 p v f e d h)
 (out:derives G (row F0 v (app (f 4) (f 5)) t)) (rt:derives G (row F0 v (f 6) V)):
 derives G (result p e d (v 12) (v 13) t V).
Proof.
 eapply ex_elim;[exact (ArithmeticFusedIndexedReserve.peel G _ d e h (ArithmeticFusedFramedApplicationInputs.depth (ArithmeticFusedFramedApplicationScene.earlier s)) (ArithmeticFusedFramedApplicationScene.paid s))|].
 unfold shift_formula;rewrite resren.
 match goal with |- derives (?X::?J) _=>assert (mv:ArithmeticFusedZeroFrameWitnesses.move G (X::J) S) by (intros a pa;apply under,renaming;exact pa) end.
 moved mv out rs. moved mv rt tr. pose (s1:=ArithmeticFusedFramedApplicationScene.carry _ _ _ _ _ _ _ _ _ _ _ mv s).
 eapply (ArithmeticFusedTerminalOperands.images _ (ArithmeticFusedFramedRows.F.terminal (ArithmeticFusedFramedRows.F.rename_family S F0)) _ _ _ _ _);
 [exact (ArithmeticFusedZeroStructuralInputs.fixed (ArithmeticFusedFramedApplicationScene.original s1) ArithmeticFusedZeroFrameLeaves.terminal_model)|exact rs|].
 intros J z Fh U move eq fr ur;rewrite resren.
 eapply ArithmeticFusedIndexedProductOutput.transport;[apply ArithmeticEquality.symmetry;exact eq|apply eq_reflexivity|].
 moved move tr tr2.
 pose (s2:=ArithmeticFusedFramedApplicationScene.carry _ _ _ _ _ _ _ _ _ _ _ move s1).
 eapply (at_operands _ _ _ _ _ _ _ _ _ (rn z (Var 0)) Fh U (rn z (rn S V)) s2);[|exact fr|exact ur|exact tr2].
 apply (move (Eq (rn S h) (Add (Succ Zero) (Var 0))));eapply and_right;apply here.
Defined.
End ArithmeticFusedFramedApplicationOutput.
Print Assumptions ArithmeticFusedFramedApplicationOutput.actual.
