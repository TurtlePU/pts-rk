(** Recover product formation for arbitrary named outputs of the hereditary
    worker. Open one child frame and spend one unit of the standing window. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticOrderDifference ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionLeaves ArithmeticTypedEnvironmentSyntax ArithmeticFusedBinderAssembly
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroStructuralInputs
 ArithmeticFusedSpineBinder ArithmeticFusedIndexedFormationChildren ArithmeticFusedIndexedFormationOutputs ArithmeticFusedFramedRows
 ArithmeticFusedFramedRowsDispatch ArithmeticFusedFramedSetup ArithmeticFusedIndexedProductRows ArithmeticFusedIndexedReserve ArithmeticFusedFutureGuardedFrame.
Module ArithmeticFusedIndexedProductOutput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module R:=ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Module D0:=ArithmeticFusedFramedRowsDispatch.ArithmeticFusedFramedRowsDispatch.
Module I:=ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module U:=ArithmeticFusedFramedSetup.ArithmeticFusedFramedSetup.
Module P:=R.R. Module B:=R.B.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero).
Local Abbreviation sort:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation mkp f:=(I.pmap f). Local Abbreviation N F0:=(B.T.carrier (F.origin F0)).
Record scene G PF F0 p v f e d h:=Scene {
 ready:D0.ready G PF (F0,p); resources:U.ready G F0 p; original:I.context G F0 v I.Product f;
 domain:derives G (R.spec F0 p (f 0) (f 1) e d (f 2) (sort (f 7)));
 codomain:derives G (R.spec F0 p (Succ (f 0)) (ext (f 1) (f 2)) e (Succ d) (f 3) (sort (f 9)));
 depth:derives G (Le (Succ d) (N F0)); paid:derives G (Le (Add (N F0) e) (Add d h)); span:derives G (Le h (P.Q.amount (P.core p)));
 lookup:derives G (B.L.state (P.core p) (P.seed p) (Add (P.initial p) d) (v 12) (v 13));
 slots:derives G (B.X.slots (F.origin F0) (F.terminal F0) (P.world p h) (P.seed p) (B.top (F.origin F0) p) (f 0) (f 1) (v 12) (v 13) (v 14)) }.
Arguments ready {G PF F0 p v f e d h} _. Arguments resources {G PF F0 p v f e d h} _.
Arguments original {G PF F0 p v f e d h} _. Arguments domain {G PF F0 p v f e d h} _. Arguments codomain {G PF F0 p v f e d h} _.
Arguments depth {G PF F0 p v f e d h} _. Arguments paid {G PF F0 p v f e d h} _. Arguments span {G PF F0 p v f e d h} _.
Arguments lookup {G PF F0 p v f e d h} _. Arguments slots {G PF F0 p v f e d h} _.
Definition carry G J z PF F0 p v f e d h (mv:V.move G J z) (s:scene G PF F0 p v f e d h):
 scene J (P.F.ren z PF) (F.rename_family z F0) (P.map (rn z) p) (mkp z v) (mkp z f) (rn z e) (rn z d) (rn z h).
Proof.
 constructor;[exact (D0.carry G J z PF (F0,p) mv (ready s))|exact (U.carry G J z F0 p mv (resources s))|
 exact (I.lifted_context G J z mv F0 v I.Product f (original s))| | |exact (mv _ (depth s))|exact (mv _ (paid s))|exact (mv _ (span s))| |].
 - pose proof (mv _ (domain s)) as dm;rewrite R.spec_ren,ArithmeticArgumentPruning.unary_rename in dm;exact dm.
 - pose proof (mv _ (codomain s)) as co;rewrite R.spec_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in co;exact co.
 - pose proof (mv _ (lookup s)) as sc;rewrite B.L.state_ren in sc;exact sc.
 - pose proof (mv _ (slots s)) as sl;rewrite B.X.slots_ren in sl;exact sl.
Defined.
Definition result p e d n D u X:=B.X.result (P.world p e) (P.seed p) (Add (P.initial p) d) n D u X.
Lemma result_ren p e d n D u X z:rename_formula z (result p e d n D u X)=result (P.map (rn z) p) (rn z e) (rn z d) (rn z n) (rn z D) (rn z u) (rn z X).
Proof. unfold result;rewrite B.X.result_ren;reflexivity. Qed.
Definition named G PF F0 p v f e d h X Z y (s:scene G PF F0 p v f e d h)
 (remaining:derives G (Eq h (Add one y)))
 (run:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) (pi X Z))):
 derives G (result p e d (v 12) (v 13) (pi X Z) (sort (f 11))).
Proof.
 pose proof (ArithmeticFusedSpineBinder.annotation G (F.terminal F0) false Zero (v 12) (v 14) (f 2) (f 3) X Z
 (I.fixed (original s) ArithmeticFusedZeroFrameLeaves.terminal_model) run) as ann.
 eapply (V.frame G F0 (f 0) (f 1) (f 2) (v 12) (v 13) (v 14) X);[exact (ArithmeticFusedIndexedFormationChildren.choose G F0 v I.Product f X (original s) ann)|].
 intros J t mv z bs ch;rewrite result_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof (carry G J t PF F0 p v f e d h mv s) as earlier.
 pose proof (mv _ run) as rp;rewrite replaced_rename,!ArithmeticBinaryConstructors.binary_rename in rp.
 exact (ArithmeticFusedIndexedProductRows.row J (P.F.ren t PF) (F.rename_family t F0) (P.map (rn t) p) (mkp t v) z (mkp t f)
 (rn t X) (rn t Z) (rn t e) (rn t d) (rn t h) (rn t y) (ready earlier) (resources earlier) (original earlier)
 bs ch rp (domain earlier) (codomain earlier) (depth earlier) (paid earlier) (span earlier) (mv _ remaining) (lookup earlier) (slots earlier)).
Defined.
Definition with_reserve G PF F0 p v f e d h X Z (s:scene G PF F0 p v f e d h)
 (run:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) (pi X Z))):
 derives G (result p e d (v 12) (v 13) (pi X Z) (sort (f 11))).
Proof.
 eapply ex_elim;[exact (ArithmeticFusedIndexedReserve.peel G (N F0) d e h (depth s) (paid s))|].
 unfold shift_formula;rewrite result_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 match goal with |- derives (?F0::?J) _=>assert (mv:V.move G (F0::J) S) by (intros a pa;apply under,renaming;exact pa) end.
 pose proof (mv _ run) as rp;rewrite replaced_rename,!ArithmeticBinaryConstructors.binary_rename in rp.
 eapply (named _ (P.F.ren S PF) (F.rename_family S F0) (P.map (rn S) p) (mkp S v) (mkp S f)
 (rn S e) (rn S d) (rn S h) (rn S X) (rn S Z) (Var 0));[exact (carry _ _ _ _ _ _ _ _ _ _ _ mv s)|eapply and_right;apply here|exact rp].
Defined.
Definition transport G P0 seed g n D u A t T0 (et:derives G (Eq t u)) (eA:derives G (Eq T0 A))
 (h:derives G (B.X.result P0 seed g n D t T0)):derives G (B.X.result P0 seed g n D u A).
Proof.
 pose proof (eq_subst G t u (B.X.result (P.W.ren S P0) (shift_term seed) (shift_term g) (shift_term n) (shift_term D) (Var 0) (shift_term T0)) et) as left.
 pose proof (eq_subst G T0 A (B.X.result (P.W.ren S P0) (shift_term seed) (shift_term g) (shift_term n) (shift_term D) (shift_term u) (Var 0)) eA) as right.
 unfold inst in left,right;rewrite !B.X.result_sub,!ArithmeticFusedFutureGuardedFrame.parameters_inst,!instantiate_shift_term in left,right;exact (right (left h)).
Defined.
Definition actual G PF F0 p v f e d h u V0 (s:scene G PF F0 p v f e d h)
 (subject:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (pi (f 2) (f 3)) u))
 (classifier:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) (sort (f 11)) V0)):
 derives G (result p e d (v 12) (v 13) u V0).
Proof.
 pose proof (I.fixed (original s) ArithmeticFusedZeroFrameLeaves.terminal_model) as mh.
 pose proof (ArithmeticHereditaryFunctionLeaves.sort_value G (ArithmeticFusedBinderAssembly.worker (F.terminal F0)) Zero (v 12) (v 14) (f 11) V0
   (ArithmeticFusedBinderAssembly.functional _ _ mh) classifier) as cl.
 eapply (ArithmeticFusedIndexedFormationOutputs.split G (F.terminal F0) false Zero (v 12) (v 14) (f 2) (f 3) u);[exact mh|exact subject|].
 intros J z mv X Z eq rp;rewrite result_ren. pose proof (mv _ cl) as cz;cbn [rename_formula] in cz;rewrite ArithmeticArgumentPruning.unary_rename in cz.
 eapply transport;[exact eq|exact cz|]. exact (with_reserve J (P.F.ren z PF) (F.rename_family z F0) (P.map (rn z) p) (mkp z v) (mkp z f)
 (rn z e) (rn z d) (rn z h) X Z (carry _ _ _ _ _ _ _ _ _ _ _ mv s) rp).
Defined.
End ArithmeticFusedIndexedProductOutput.
Print Assumptions ArithmeticFusedIndexedProductOutput.actual.
