(** Align the original abstraction annotation with its readback in the
    extended source context and in the product returned by the typing rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedFamilyInvariant ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroStructuralInputs ArithmeticFusedZeroStructuralReadback
 ArithmeticFusedFramedRows ArithmeticFusedFramedRowsFamily ArithmeticFusedFramedRowsUse ArithmeticFusedFramedRowsDispatch
 ArithmeticFusedFramedSetup ArithmeticFactTransport ArithmeticFusedFramedLambdaOutput.
Module ArithmeticFusedFramedLambdaSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module I:=ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Module S0:=ArithmeticFusedZeroStructuralReadback.ArithmeticFusedZeroStructuralReadback.
Module R:=ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Module B:=R.B. Module P:=R.R.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module D0:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Module C0:=ArithmeticFusedFramedLambdaOutput.ArithmeticFusedFramedLambdaOutput.
Module U:=ArithmeticFusedFramedSetup.ArithmeticFusedFramedSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation N F0:=(B.T.carrier (F.origin F0)).
Record original G PF F0 p f e d a cert:=Original {
 ready:D0.ready G PF (F0,p); setup:U.ready G F0 p;
 raw:forall i,derives G (S0.raw F0 I.Abstraction f a i); read:derives G (S0.declaration I.Abstraction F0 f a cert);
 dom:derives G (R.spec F0 p (f 0) (f 1) e d (f 2) (sort (f 7)));
 cod:derives G (R.spec F0 p (Succ (f 0)) (ext (f 1) a) e (Succ d) (f 3) (sort (f 9)));
 body:derives G (R.spec F0 p (Succ (f 0)) (ext (f 1) a) e (Succ d) (f 4) (f 3));
 depth:derives G (Le (Succ d) (N F0)) }.
Arguments ready {G PF F0 p f e d a cert} _. Arguments setup {G PF F0 p f e d a cert} _. Arguments raw {G PF F0 p f e d a cert} _ _.
Arguments read {G PF F0 p f e d a cert} _. Arguments dom {G PF F0 p f e d a cert} _. Arguments cod {G PF F0 p f e d a cert} _.
Arguments body {G PF F0 p f e d a cert} _.
Arguments depth {G PF F0 p f e d a cert} _.
Definition carry G J z PF F0 p f e d a cert (mv:V.move G J z) (s:original G PF F0 p f e d a cert):
 original J (P.F.ren z PF) (F.rename_family z F0) (P.map (rn z) p) (I.pmap z f) (rn z e) (rn z d) (rn z a) (rn z cert).
Proof.
 constructor;[exact (D0.carry _ _ _ _ _ mv (ready s))|exact (U.carry _ _ _ _ _ mv (setup s))| | | | | |exact (mv _ (depth s))].
 - intro l;pose proof (mv _ (raw s l)) as h;rewrite S0.raw_ren in h;exact h.
 - pose proof (mv _ (read s)) as h;rewrite S0.declaration_ren in h;exact h.
 - pose proof (mv _ (dom s)) as h;rewrite R.spec_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - pose proof (mv _ (cod s)) as h;rewrite R.spec_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - pose proof (mv _ (body s)) as h;rewrite R.spec_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
Defined.
Definition query G PF F0 p v f e d h a cert u V0 (s:original G PF F0 p f e d a cert)
 (bounds:forall i,i<15->derives G (Le (v i) (F.box F0))) (state:derives G (F.state F0 v (f 0) (f 1)))
 (normal:derives G (nf (F.terminal F0) (f 0) (lam (f 2) (f 4))))
 (paid:derives G (Le (Add (N F0) e) (Add d h))) (span:derives G (Le h (P.Q.amount (P.core p))))
 (lookup:derives G (B.L.state (P.core p) (P.seed p) (Add (P.initial p) d) (v 12) (v 13)))
 (slots:derives G (B.X.slots (F.origin F0) (F.terminal F0) (P.world p h) (P.seed p) (B.top (F.origin F0) p) (f 0) (f 1) (v 12) (v 13) (v 14)))
 (subj:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (lam (f 2) (f 4)) u))
 (classifier:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi a (f 3)) V0)):
 derives G (C0.A.result p e d (v 12) (v 13) u V0).
Proof.
 pose proof (D0.source _ _ _ (ready s)) as model.
 pose proof (S0.annotation_equal G F0 I.Abstraction f a cert model normal (read s)) as eq.
 pose proof (ArithmeticBinaryConstructors.binary_equal G GExtend (f 1) a (f 1) (f 2) (eq_reflexivity _ _) eq) as cx.
 assert (child:derives G (R.spec F0 p (Succ (f 0)) (ext (f 1) (f 2)) e (Succ d) (f 3) (sort (f 9)))).
 { exact (P.I.equal_C ArithmeticFusedFramedRowsFamily.schema G (ArithmeticFusedFramedRowsFamily.Family (F.origin F0) (F0,p) e (Succ d))
   _ _ _ _ _ cx (cod s)). }
 assert (brow:derives G (R.spec F0 p (Succ (f 0)) (ext (f 1) (f 2)) e (Succ d) (f 4) (f 3))).
 { exact (P.I.equal_C ArithmeticFusedFramedRowsFamily.schema G (ArithmeticFusedFramedRowsFamily.Family (F.origin F0) (F0,p) e (Succ d))
   _ _ _ _ _ cx (body s)). }
 assert (cl:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) V0)).
 { eapply ArithmeticFactTransport.transport;[|exact classifier]. do 3 (split;[apply eq_reflexivity|]);split;
   [apply ArithmeticBinaryConstructors.binary_equal;[exact eq|apply eq_reflexivity]|split;[apply eq_reflexivity|exact tt]]. }
 eapply (C0.actual G PF F0 p v f e d h u V0);[|exact subj|exact cl].
 constructor;[exact (ready s)|exact (setup s)| |exact (dom s)|exact child|exact brow|exact (depth s)|exact paid|exact span|exact lookup|exact slots].
 constructor;[exact model|exact (U.provider (setup s))|exact (U.data_bound (setup s))|exact bounds|exact state|].
 exact (S0.aligned G F0 I.Abstraction f a normal eq (raw s)).
Defined.
Definition output G PF F0 p v f e d a cert (s:original G PF F0 p f e d a cert)
 (bounds:forall i,i<15->derives G (Le (v i) (F.box F0))) (state:derives G (F.state F0 v (f 0) (f 1)))
 (normal:derives G (nf (F.terminal F0) (f 0) (lam (f 2) (f 4)))):
 derives G (R.outputs F0 p (f 0) (f 1) e d (lam (f 2) (f 4)) (pi a (f 3)) (v 12) (v 13) (v 14)).
Proof.
 apply ArithmeticFusedFramedRowsUse.actual;intros J z mv h u V0. rewrite !ArithmeticBinaryConstructors.binary_rename.
 unfold R.point;do 8 apply imp_intro. match goal with |- derives ?K _=>assert (go:V.move G K z) by (intros q hq;do 8 apply under;exact (mv _ hq)) end.
 pose proof (go _ state) as st;rewrite ArithmeticFusedZeroFrameActions.state_ren in st.
 pose proof (go _ normal) as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf0.
 eapply (query _ (P.F.ren z PF) (F.rename_family z F0) (P.map (rn z) p) (I.pmap z v) (I.pmap z f)
 (rn z e) (rn z d) h (rn z a) (rn z cert) u V0 (carry _ _ _ _ _ _ _ _ _ _ _ go s));
 [intros i small;exact (go _ (bounds i small))|exact st|exact nf0|do 6 apply under;apply here|
 do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here].
Defined.
Definition spec G PF F0 p f e d a cert (s:original G PF F0 p f e d a cert):
 derives G (R.spec F0 p (f 0) (f 1) e d (lam (f 2) (f 4)) (pi a (f 3))).
Proof.
 apply ArithmeticFusedFramedRowsUse.fields;intros J z mv v bound state norm.
 rewrite !ArithmeticBinaryConstructors.binary_rename;rewrite ArithmeticBinaryConstructors.binary_rename in norm.
 exact (output J (P.F.ren z PF) (F.rename_family z F0) (P.map (rn z) p) v (I.pmap z f)
 (rn z e) (rn z d) (rn z a) (rn z cert) (carry _ _ _ _ _ _ _ _ _ _ _ mv s) bound state norm).
Defined.
End ArithmeticFusedFramedLambdaSource.
Print Assumptions ArithmeticFusedFramedLambdaSource.spec.
