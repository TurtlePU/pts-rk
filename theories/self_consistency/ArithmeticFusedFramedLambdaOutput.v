(** Open the actual lambda and product computations. Determinacy of their
    common annotation permits one child frame for the body and its type. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticOrderDifference ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionality ArithmeticFactTransport ArithmeticFusedIndexedProductOutput ArithmeticTypedEnvironmentSyntax ArithmeticFusedBinderAssembly
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroStructuralInputs
 ArithmeticFusedSpineBinder ArithmeticFusedIndexedFormationChildren ArithmeticFusedIndexedFormationOutputs ArithmeticFusedFramedRows
 ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedSetup ArithmeticFusedFramedLambdaRows ArithmeticFusedIndexedReserve ArithmeticFusedFutureGuardedFrame.
Module ArithmeticFusedFramedLambdaOutput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module R:=ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Module D0:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Module I:=ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module U:=ArithmeticFusedFramedSetup.ArithmeticFusedFramedSetup.
Module A:=ArithmeticFusedIndexedProductOutput.ArithmeticFusedIndexedProductOutput.
Module P:=R.R. Module B:=R.B.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero).
Local Abbreviation lam:=(binary TLam). Local Abbreviation sort:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation mkp f:=(I.pmap f). Local Abbreviation N F0:=(B.T.carrier (F.origin F0)).
Record scene G PF F0 p v f e d h:=Scene {
 ready:D0.ready G PF (F0,p); resources:U.ready G F0 p; original:I.context G F0 v I.Abstraction f;
 domain:derives G (R.spec F0 p (f 0) (f 1) e d (f 2) (sort (f 7)));
 codomain:derives G (R.spec F0 p (Succ (f 0)) (ext (f 1) (f 2)) e (Succ d) (f 3) (sort (f 9)));
 body:derives G (R.spec F0 p (Succ (f 0)) (ext (f 1) (f 2)) e (Succ d) (f 4) (f 3));
 depth:derives G (Le (Succ d) (N F0)); paid:derives G (Le (Add (N F0) e) (Add d h)); span:derives G (Le h (P.Q.amount (P.core p)));
 lookup:derives G (B.L.state (P.core p) (P.seed p) (Add (P.initial p) d) (v 12) (v 13));
 slots:derives G (B.X.slots (F.origin F0) (F.terminal F0) (P.world p h) (P.seed p) (B.top (F.origin F0) p) (f 0) (f 1) (v 12) (v 13) (v 14)) }.
Arguments ready {G PF F0 p v f e d h} _. Arguments resources {G PF F0 p v f e d h} _.
Arguments original {G PF F0 p v f e d h} _. Arguments domain {G PF F0 p v f e d h} _. Arguments codomain {G PF F0 p v f e d h} _.
Arguments body {G PF F0 p v f e d h} _.
Arguments depth {G PF F0 p v f e d h} _. Arguments paid {G PF F0 p v f e d h} _. Arguments span {G PF F0 p v f e d h} _.
Arguments lookup {G PF F0 p v f e d h} _. Arguments slots {G PF F0 p v f e d h} _.
Definition carry G J z PF F0 p v f e d h (mv:V.move G J z) (s:scene G PF F0 p v f e d h):
 scene J (P.F.ren z PF) (F.rename_family z F0) (P.map (rn z) p) (mkp z v) (mkp z f) (rn z e) (rn z d) (rn z h).
Proof.
 constructor;[exact (D0.carry G J z PF (F0,p) mv (ready s))|exact (U.carry G J z F0 p mv (resources s))|
 exact (I.lifted_context G J z mv F0 v I.Abstraction f (original s))| | | |exact (mv _ (depth s))|exact (mv _ (paid s))|exact (mv _ (span s))| |].
 - pose proof (mv _ (domain s)) as dm;rewrite R.spec_ren,ArithmeticArgumentPruning.unary_rename in dm;exact dm.
 - pose proof (mv _ (codomain s)) as co;rewrite R.spec_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in co;exact co.
 - pose proof (mv _ (body s)) as bo;rewrite R.spec_ren,ArithmeticBinaryConstructors.binary_rename in bo;exact bo.
 - pose proof (mv _ (lookup s)) as sc;rewrite B.L.state_ren in sc;exact sc.
 - pose proof (mv _ (slots s)) as sl;rewrite B.X.slots_ren in sl;exact sl.
Defined.
Local Abbreviation result:=A.result.
Definition named G PF F0 p v f e d h X b Z y (s:scene G PF F0 p v f e d h)
 (remaining:derives G (Eq h (Add one y)))
 (subj:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (lam (f 2) (f 4)) (lam X b)))
 (run:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) (pi X Z))):
 derives G (result p e d (v 12) (v 13) (lam X b) (pi X Z)).
Proof.
 pose proof (ArithmeticFusedSpineBinder.annotation G (F.terminal F0) false Zero (v 12) (v 14) (f 2) (f 3) X Z
 (I.fixed (original s) ArithmeticFusedZeroFrameLeaves.terminal_model) run) as ann.
 eapply (V.frame G F0 (f 0) (f 1) (f 2) (v 12) (v 13) (v 14) X);[exact (ArithmeticFusedIndexedFormationChildren.choose G F0 v I.Abstraction f X (original s) ann)|].
 intros J t mv z bs ch;rewrite A.result_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof (carry G J t PF F0 p v f e d h mv s) as earlier.
 pose proof (mv _ subj) as su;rewrite replaced_rename,!ArithmeticBinaryConstructors.binary_rename in su.
 pose proof (mv _ run) as rp;rewrite replaced_rename,!ArithmeticBinaryConstructors.binary_rename in rp.
 exact (ArithmeticFusedFramedLambdaRows.row J (P.F.ren t PF) (F.rename_family t F0) (P.map (rn t) p) (mkp t v) z (mkp t f)
 (rn t X) (rn t b) (rn t Z) (rn t e) (rn t d) (rn t h) (rn t y) (ready earlier) (resources earlier) (original earlier)
 bs ch su rp (domain earlier) (codomain earlier) (body earlier) (depth earlier) (paid earlier) (span earlier) (mv _ remaining) (lookup earlier) (slots earlier)).
Defined.
Definition with_reserve G PF F0 p v f e d h X b Z (s:scene G PF F0 p v f e d h)
 (subj:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (lam (f 2) (f 4)) (lam X b)))
 (run:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) (pi X Z))):
 derives G (result p e d (v 12) (v 13) (lam X b) (pi X Z)).
Proof.
 eapply ex_elim;[exact (ArithmeticFusedIndexedReserve.peel G (N F0) d e h (depth s) (paid s))|].
 unfold shift_formula;rewrite A.result_ren,!ArithmeticBinaryConstructors.binary_rename.
 match goal with |- derives (?F0::?J) _=>assert (mv:V.move G (F0::J) S) by (intros a pa;apply under,renaming;exact pa) end.
 pose proof (mv _ subj) as su;rewrite replaced_rename,!ArithmeticBinaryConstructors.binary_rename in su.
 pose proof (mv _ run) as rp;rewrite replaced_rename,!ArithmeticBinaryConstructors.binary_rename in rp.
 eapply (named _ (P.F.ren S PF) (F.rename_family S F0) (P.map (rn S) p) (mkp S v) (mkp S f)
 (rn S e) (rn S d) (rn S h) (rn S X) (rn S b) (rn S Z) (Var 0));[exact (carry _ _ _ _ _ _ _ _ _ _ _ mv s)|eapply and_right;apply here|exact su|exact rp].
Defined.

Definition matched G PF F0 p v f e d h X b Y Z (s:scene G PF F0 p v f e d h)
 (subj:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (lam (f 2) (f 4)) (lam X b)))
 (classifier:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) (pi Y Z))):
 derives G (result p e d (v 12) (v 13) (lam X b) (pi Y Z)).
Proof.
 pose proof (I.fixed (original s) ArithmeticFusedZeroFrameLeaves.terminal_model) as mh.
 pose (ann:=ArithmeticFusedSpineBinder.annotation G (F.terminal F0)).
 pose proof (ann true Zero (v 12) (v 14) (f 2) (f 4) X b mh subj) as rx.
 pose proof (ann false Zero (v 12) (v 14) (f 2) (f 3) Y Z mh classifier) as ry.
 pose proof (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticFusedBinderAssembly.worker (F.terminal F0))
   Zero (v 12) (v 14) (f 2) X Y (ArithmeticFusedBinderAssembly.functional _ _ mh) rx ry) as common.
 pose proof (ArithmeticBinaryConstructors.binary_equal G TPi X Z Y Z common (eq_reflexivity _ _)) as cl.
 eapply A.transport;[apply eq_reflexivity|exact cl|].
 eapply (with_reserve G PF F0 p v f e d h X b Z s subj).
 eapply ArithmeticFactTransport.transport;[|exact classifier].
 do 4 (split;[apply eq_reflexivity|]);split;[apply symmetry;exact cl|exact tt].
Defined.
Definition with_classifier G PF F0 p v f e d h X b V0 (s:scene G PF F0 p v f e d h)
 (subj:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (lam (f 2) (f 4)) (lam X b)))
 (classifier:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) V0)):
 derives G (result p e d (v 12) (v 13) (lam X b) V0).
Proof.
 eapply (ArithmeticFusedIndexedFormationOutputs.split G (F.terminal F0) false Zero (v 12) (v 14) (f 2) (f 3) V0);
 [exact (I.fixed (original s) ArithmeticFusedZeroFrameLeaves.terminal_model)|exact classifier|].
 intros J t mv Y Z eq rp;rewrite A.result_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ subj) as su;rewrite replaced_rename,!ArithmeticBinaryConstructors.binary_rename in su.
 eapply A.transport;[apply eq_reflexivity|exact eq|].
 exact (matched J (P.F.ren t PF) (F.rename_family t F0) (P.map (rn t) p) (mkp t v) (mkp t f)
 (rn t e) (rn t d) (rn t h) (rn t X) (rn t b) Y Z (carry _ _ _ _ _ _ _ _ _ _ _ mv s) su rp).
Defined.
Definition actual G PF F0 p v f e d h u V0 (s:scene G PF F0 p v f e d h)
 (subject:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (lam (f 2) (f 4)) u))
 (classifier:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) V0)):
 derives G (result p e d (v 12) (v 13) u V0).
Proof.
 eapply (ArithmeticFusedIndexedFormationOutputs.split G (F.terminal F0) true Zero (v 12) (v 14) (f 2) (f 4) u);
 [exact (I.fixed (original s) ArithmeticFusedZeroFrameLeaves.terminal_model)|exact subject|].
 intros J t mv X b eq su;rewrite A.result_ren.
 pose proof (mv _ classifier) as cl;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in cl.
 eapply A.transport;[exact eq|apply eq_reflexivity|].
 exact (with_classifier J (P.F.ren t PF) (F.rename_family t F0) (P.map (rn t) p) (mkp t v) (mkp t f)
 (rn t e) (rn t d) (rn t h) X b (rn t V0) (carry _ _ _ _ _ _ _ _ _ _ _ mv s) su cl).
Defined.
End ArithmeticFusedFramedLambdaOutput.
Print Assumptions ArithmeticFusedFramedLambdaOutput.actual.
