(** Carry the five earlier typings, their physical context and the fixed
    readback allowance through each bounded choice of actual outputs. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticTypedEnvironmentSyntax ArithmeticFusedFramedRows
 ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFramedApplicationInputs
 ArithmeticFusedIndexedApplicationSquare ArithmeticFusedIndexedApplicationBudget ArithmeticFusedZeroApplicationClosure.
Module ArithmeticFusedFramedApplicationScene.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition allowance F0 p:=ArithmeticFusedIndexedApplicationSquare.room (ArithmeticFusedFramedRows.R.core p) (ArithmeticFusedFramedRows.R.price p)
 (ArithmeticFusedZeroApplicationClosure.capacity (ArithmeticFusedFramedRows.F.terminal F0)).
Lemma allowance_ren F0 p z:rename_formula z (allowance F0 p)=allowance (ArithmeticFusedFramedRows.F.rename_family z F0) (ArithmeticFusedFramedRows.R.map (rn z) p).
Proof. unfold allowance;rewrite ArithmeticFusedIndexedApplicationBudget.room_ren,ArithmeticFusedZeroApplicationClosure.capacity_rename;reflexivity. Qed.
Record scene G PF F0 p v f e d h:=Scene {
 earlier:ArithmeticFusedFramedApplicationInputs.inputs G PF F0 p f e d; original:ArithmeticFusedZeroStructuralInputs.context G F0 v ArithmeticFusedZeroStructuralInputs.Application f;
 replay:derives G (allowance F0 p);
 paid:derives G (Le (Add (ArithmeticFusedFramedRows.B.T.carrier (ArithmeticFusedFramedRows.F.origin F0)) e) (Add d h)); span:derives G (Le h (ArithmeticFusedFramedRows.R.Q.amount (ArithmeticFusedFramedRows.R.core p)));
 lookup:derives G (ArithmeticFusedFramedRows.B.L.state (ArithmeticFusedFramedRows.R.core p) (ArithmeticFusedFramedRows.R.seed p) (Add (ArithmeticFusedFramedRows.R.initial p) d) (v 12) (v 13));
 slots:derives G (ArithmeticFusedFramedRows.B.X.slots (ArithmeticFusedFramedRows.F.origin F0) (ArithmeticFusedFramedRows.F.terminal F0) (ArithmeticFusedFramedRows.R.world p h) (ArithmeticFusedFramedRows.R.seed p) (ArithmeticFusedFramedRows.B.top (ArithmeticFusedFramedRows.F.origin F0) p)
  (f 0) (f 1) (v 12) (v 13) (v 14)) }.
Arguments earlier {G PF F0 p v f e d h} _. Arguments original {G PF F0 p v f e d h} _.
Arguments replay {G PF F0 p v f e d h} _. Arguments paid {G PF F0 p v f e d h} _.
Arguments span {G PF F0 p v f e d h} _. Arguments lookup {G PF F0 p v f e d h} _. Arguments slots {G PF F0 p v f e d h} _.
Definition carry G J z PF F0 p v f e d h (mv:ArithmeticFusedZeroFrameWitnesses.move G J z) (s:scene G PF F0 p v f e d h):
 scene J (ArithmeticFusedFramedRows.R.F.ren z PF) (ArithmeticFusedFramedRows.F.rename_family z F0) (ArithmeticFusedFramedRows.R.map (rn z) p) (ArithmeticFusedZeroStructuralInputs.pmap z v) (ArithmeticFusedZeroStructuralInputs.pmap z f) (rn z e) (rn z d) (rn z h).
Proof.
 constructor;[exact (ArithmeticFusedFramedApplicationInputs.carry _ _ _ _ _ _ _ _ _ mv (earlier s))|exact (ArithmeticFusedZeroStructuralInputs.lifted_context _ _ _ mv _ _ _ _ (original s))|
 rewrite <-allowance_ren;exact (mv _ (replay s))|exact (mv _ (paid s))|exact (mv _ (span s))| |].
 - pose proof (mv _ (lookup s)) as l;rewrite ArithmeticFusedFramedRows.B.L.state_ren in l;exact l.
 - pose proof (mv _ (slots s)) as l;rewrite ArithmeticFusedFramedRows.B.X.slots_ren in l;exact l.
Defined.
End ArithmeticFusedFramedApplicationScene.
Print Assumptions ArithmeticFusedFramedApplicationScene.carry.
