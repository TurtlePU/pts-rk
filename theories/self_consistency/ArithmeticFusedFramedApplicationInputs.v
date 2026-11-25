(** The five strict source typings used by dependent application.  Only its
    open codomain is queried at the successor binder depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticOrderDeductions
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFusedFramedRows ArithmeticFusedFramedRowsDispatch
 ArithmeticFusedFramedSetup ArithmeticFusedZeroStructuralReadback ArithmeticFusedZeroStructuralInputs
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFramedPremise.
Module ArithmeticFusedFramedApplicationInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation spec:=ArithmeticFusedFramedRows.spec.
Local Abbreviation ready:=ArithmeticFusedFramedRowsDispatch.ready. Local Abbreviation setup:=ArithmeticFusedFramedSetup.ready.
Local Abbreviation App:=ArithmeticFusedZeroStructuralInputs.Application.
Local Abbreviation raw:=ArithmeticFusedZeroStructuralReadback.raw.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation origin:=ArithmeticFusedFramedRows.F.origin.
Local Abbreviation rn:=rename_term. Local Abbreviation sort:=(unary TSort).
Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Record inputs G PF F0 p (f:nat->term) e d:=Inputs {
 dispatch:ready G PF (F0,p); resources:setup G F0 p;
 ungraded:forall i,derives G (raw F0 App f (f 2) i);
 argument_type:derives G (ty (origin F0) (f 0) (f 1) (f 5) (f 2));
 result_type:derives G (ty (origin F0) (f 0) (f 1) (f 6) (sort (f 9)));
 domain:derives G (spec F0 p (f 0) (f 1) e d (f 2) (sort (f 7)));
 codomain:derives G (spec F0 p (Succ (f 0)) (ext (f 1) (f 2)) e (Succ d) (f 3) (sort (f 9)));
 head:derives G (spec F0 p (f 0) (f 1) e d (f 4) (pi (f 2) (f 3)));
 argument:derives G (spec F0 p (f 0) (f 1) e d (f 5) (f 2));
 computed:derives G (spec F0 p (f 0) (f 1) e d (f 6) (sort (f 9)));
 depth:derives G (Le (Succ d) (ArithmeticFusedFramedRows.B.T.carrier (origin F0))) }.
Arguments dispatch {G PF F0 p f e d} _.
Arguments resources {G PF F0 p f e d} _.
Arguments ungraded {G PF F0 p f e d} _ _.
Arguments argument_type {G PF F0 p f e d} _.
Arguments result_type {G PF F0 p f e d} _.
Arguments domain {G PF F0 p f e d} _.
Arguments codomain {G PF F0 p f e d} _.
Arguments head {G PF F0 p f e d} _.
Arguments argument {G PF F0 p f e d} _.
Arguments computed {G PF F0 p f e d} _.
Arguments depth {G PF F0 p f e d} _.
Definition carry G J z PF F0 p f e d (mv:ArithmeticFusedZeroFrameWitnesses.move G J z) (h:inputs G PF F0 p f e d):
 inputs J (ArithmeticFusedFramedRows.R.F.ren z PF) (ArithmeticFusedFramedRows.F.rename_family z F0)
 (ArithmeticFusedFramedRows.R.map (rn z) p) (ArithmeticFusedZeroStructuralInputs.pmap z f) (rn z e) (rn z d).
Proof.
 constructor;[exact (ArithmeticFusedFramedRowsDispatch.carry _ _ _ _ _ mv (dispatch h))|
   exact (ArithmeticFusedFramedSetup.carry _ _ _ _ _ mv (resources h))| | | | | | | | |exact (mv _ (depth h))].
 - intro i;pose proof (mv _ (ungraded h i)) as t;rewrite ArithmeticFusedZeroStructuralReadback.raw_ren in t;exact t.
 - pose proof (mv _ (argument_type h)) as t;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in t;exact t.
 - pose proof (mv _ (result_type h)) as t;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in t;exact t.
 - pose proof (mv _ (domain h)) as t;rewrite ArithmeticFusedFramedRows.spec_ren,ArithmeticArgumentPruning.unary_rename in t;exact t.
 - pose proof (mv _ (codomain h)) as t;rewrite ArithmeticFusedFramedRows.spec_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in t;exact t.
 - pose proof (mv _ (head h)) as t;rewrite ArithmeticFusedFramedRows.spec_ren,ArithmeticBinaryConstructors.binary_rename in t;exact t.
 - pose proof (mv _ (argument h)) as t;rewrite ArithmeticFusedFramedRows.spec_ren in t;exact t.
 - pose proof (mv _ (computed h)) as t;rewrite ArithmeticFusedFramedRows.spec_ren,ArithmeticArgumentPruning.unary_rename in t;exact t.
Defined.
End ArithmeticFusedFramedApplicationInputs.
Print Assumptions ArithmeticFusedFramedApplicationInputs.carry.
