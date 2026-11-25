(** Reconstruct the source-level dependent application observation at every
    captured frame from the named physical application. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticBinaryConstructors
 ArithmeticFusedFramedRows ArithmeticFusedFramedRowsUse ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedSetup
 ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroStructuralReadback ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameActions
 ArithmeticFusedFramedApplicationInputs ArithmeticFusedFramedApplicationScene ArithmeticFusedFramedApplicationOutput.
Module ArithmeticFusedFramedApplicationSource.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation app:=(binary TApp). Local Abbreviation rn:=rename_term.
Definition output G PF F0 p v f e d (inputs:ArithmeticFusedFramedApplicationInputs.inputs G PF F0 p f e d) (fund:derives G (ArithmeticFusedFramedApplicationScene.allowance F0 p))
 (bounds:forall i,i<15->derives G (Le (v i) (ArithmeticFusedFramedRows.F.box F0))) (state:derives G (ArithmeticFusedFramedRows.F.state F0 v (f 0) (f 1)))
 (norm:derives G (ArithmeticHereditaryNormalSyntax.normal (ArithmeticFusedFramedRows.F.terminal F0) (f 0) (app (f 4) (f 5)))):
 derives G (ArithmeticFusedFramedRows.outputs F0 p (f 0) (f 1) e d (app (f 4) (f 5)) (f 6) (v 12) (v 13) (v 14)).
Proof.
 apply ArithmeticFusedFramedRowsUse.actual;intros J z mv h u V. rewrite ArithmeticBinaryConstructors.binary_rename.
 unfold ArithmeticFusedFramedRows.point;do 8 apply imp_intro. match goal with |- derives ?K _=>assert (go:ArithmeticFusedZeroFrameWitnesses.move G K z) by (intros q hq;do 8 apply under;exact (mv _ hq)) end.
 pose proof (go _ state) as st;rewrite ArithmeticFusedZeroFrameActions.state_ren in st.
 pose proof (go _ norm) as nf;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf.
 pose (inputs0:=ArithmeticFusedFramedApplicationInputs.carry _ _ _ _ _ _ _ _ _ go inputs).
 eapply (ArithmeticFusedFramedApplicationOutput.actual _ (ArithmeticFusedFramedRows.R.F.ren z PF) (ArithmeticFusedFramedRows.F.rename_family z F0) (ArithmeticFusedFramedRows.R.map (rn z) p)
  (ArithmeticFusedZeroStructuralInputs.pmap z v) (ArithmeticFusedZeroStructuralInputs.pmap z f) (rn z e) (rn z d) h u V);[|do 2 apply under;apply here|apply under,here].
 constructor;[exact inputs0| |rewrite <-ArithmeticFusedFramedApplicationScene.allowance_ren;exact (go _ fund)|do 6 apply under;apply here|
  do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here].
 pose (config:=ArithmeticFusedFramedApplicationInputs.resources inputs0).
 constructor;[exact (ArithmeticFusedFramedRowsDispatch.source _ _ _ (ArithmeticFusedFramedApplicationInputs.dispatch inputs0))|
   exact (ArithmeticFusedFramedSetup.provider config)|exact (ArithmeticFusedFramedSetup.data_bound config)|
   intros i small;exact (go _ (bounds i small))|exact st|].
 exact (ArithmeticFusedZeroStructuralReadback.aligned _ (ArithmeticFusedFramedRows.F.rename_family z F0) ArithmeticFusedZeroStructuralInputs.Application (ArithmeticFusedZeroStructuralInputs.pmap z f) (rn z (f 2)) nf (eq_reflexivity _ _) (ArithmeticFusedFramedApplicationInputs.ungraded inputs0)).
Defined.
Definition spec G PF F0 p f e d (inputs:ArithmeticFusedFramedApplicationInputs.inputs G PF F0 p f e d) (fund:derives G (ArithmeticFusedFramedApplicationScene.allowance F0 p)):
 derives G (ArithmeticFusedFramedRows.spec F0 p (f 0) (f 1) e d (app (f 4) (f 5)) (f 6)).
Proof.
 apply ArithmeticFusedFramedRowsUse.fields;intros J z mv v bounds state norm.
 rewrite ArithmeticBinaryConstructors.binary_rename;rewrite ArithmeticBinaryConstructors.binary_rename in norm.
 eapply (output J (ArithmeticFusedFramedRows.R.F.ren z PF) (ArithmeticFusedFramedRows.F.rename_family z F0) (ArithmeticFusedFramedRows.R.map (rn z) p) v (ArithmeticFusedZeroStructuralInputs.pmap z f) (rn z e) (rn z d));
 [exact (ArithmeticFusedFramedApplicationInputs.carry _ _ _ _ _ _ _ _ _ mv inputs)|rewrite <-ArithmeticFusedFramedApplicationScene.allowance_ren;exact (mv _ fund)|exact bounds|exact state|exact norm].
Defined.
End ArithmeticFusedFramedApplicationSource.
Print Assumptions ArithmeticFusedFramedApplicationSource.spec.
