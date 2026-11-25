(** A genuine functional result of a rank-one application supplies the
    next zero-reset certificate. The old certificate determines the
    returned normal form and the grade of its dependent classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryFunctionality ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftSetup ArithmeticTypedSingleSetup ArithmeticFusedZeroFrameWitnesses ArithmeticFusedBinderAssembly ArithmeticFusedRankOneBeta
 ArithmeticFusedWorkerStep ArithmeticFusedReturnedReset ArithmeticFusedSpineCertificate.
Module ArithmeticFusedSpineProgress.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation born:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation dst:=ArithmeticTypedSingleSetup.target.
Local Abbreviation md:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation ren:=ArithmeticTypedSingleSetup.rename_parameters.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation room:=ArithmeticFusedRankOneBeta.room.
Local Abbreviation size:=ArithmeticFusedRankOneBeta.output.
Local Abbreviation done N n D A t Z u:=(ArithmeticFusedWorkerStep.completed N (size n t Z u) Zero n D A t Z u).
Local Abbreviation op N n A t u v:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) ArithmeticHereditaryProgram.Apply [Succ Zero;n;lam A t;u;v]).
Local Abbreviation state:=ArithmeticFusedSpineCertificate.state.
Local Abbreviation point:=ArithmeticFusedSpineCertificate.point.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition normal_result G N n D A t C u v (M:derives G (conditions N)) (R:derives G (done N n D A t C u))
 (O:derives G (op N n A t u v)):derives G (nf N n v).
Proof.
 pose (B:=size n t C u).
 pose proof (push 2 B G _ M) as m;unfold raise in m;rewrite conditions_rename in m.
 pose proof (push 2 B G _ O) as o;unfold raise in o;rewrite ArithmeticHereditaryFacts.fact_rename in o;cbn [map] in o;rewrite ArithmeticBinaryConstructors.binary_rename in o.
 eapply (eliminate 2 B);[|exact R];unfold raise;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 match goal with |-derives (?A0::?C0) _=>pose proof (here C0 A0) as h;pose (K:=A0::C0) end.
 assert (eq:derives K (Eq (Var 1)(up 2 v))) by (eapply (ArithmeticHereditaryFunctionality.apply_unique _ (ArithmeticFusedBinderAssembly.worker (up_parameters 2 N)));
 [apply under;exact (ArithmeticFusedBinderAssembly.functional _ _ m)|get h|apply under;exact o]).
 eapply ArithmeticFactTransport.transport;[|exact (ltac:(get h):derives K (nf (up_parameters 2 N)(up 2 n)(Var 1)))];eqs.
Qed.
Record transition G O H n D A t X Z u A' t' X' Z' u':Type:=Transition {
 old_model:derives G (md O);
 new_model:derives G (md H);
 allowance:derives G (room (born O)(dst O)(src H) n D A t X Z u);
 applied:derives G (op (src H) n A t u (lam A' t'));
 function_type:derives G (typing (src H) n D (lam A' t')(pi X' Z'));
 argument_type:derives G (typing (src H) n D u' X');
 argument_normal:derives G (nf (src H) n u')}.
Arguments old_model {G O H n D A t X Z u A' t' X' Z' u'} _.
Arguments new_model {G O H n D A t X Z u A' t' X' Z' u'} _.
Arguments allowance {G O H n D A t X Z u A' t' X' Z' u'} _.
Arguments applied {G O H n D A t X Z u A' t' X' Z' u'} _.
Arguments function_type {G O H n D A t X Z u A' t' X' Z' u'} _.
Arguments argument_type {G O H n D A t X Z u A' t' X' Z' u'} _.
Arguments argument_normal {G O H n D A t X Z u A' t' X' Z' u'} _.
Definition transfer G K f (m:move G K f) O H n D A t X Z u A' t' X' Z' u' (W:transition G O H n D A t X Z u A' t' X' Z' u'):
 transition K (ren f O)(ren f H)(rn f n)(rn f D)(rn f A)(rn f t)(rn f X)(rn f Z)(rn f u)(rn f A')(rn f t')(rn f X')(rn f Z')(rn f u').
Proof. constructor.
 - rewrite <-ArithmeticTypedSingleSetup.conditions_rename;exact (m _ (old_model W)).
 - rewrite <-ArithmeticTypedSingleSetup.conditions_rename;exact (m _ (new_model W)).
 - pose proof (m _ (allowance W)) as a;rewrite ArithmeticFusedRankOneBeta.room_ren in a;exact a.
 - pose proof (m _ (applied W)) as a;rewrite ArithmeticHereditaryFacts.fact_rename in a;cbn [map] in a;rewrite !ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - pose proof (m _ (function_type W)) as a;rewrite typing_rename,!ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - pose proof (m _ (argument_type W)) as a;rewrite typing_rename in a;exact a.
 - pose proof (m _ (argument_normal W)) as a;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in a;exact a.
Qed.
Definition complete G H J n D A t X Z u (M:derives G (md H)) (MJ:derives G (conditions J))
 (Pay:derives G (room (born H)(dst H) J n D A t X Z u)) (S:derives G (state H n D A t X Z u)):
 derives G (done J n D A t Z u).
Proof.
 eapply (eliminate 2 (syntax_bound (src H)));[|exact S];unfold raise;rewrite ArithmeticFusedWorkerStep.completed_rename,ArithmeticFusedRankOneBeta.output_ren.
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (syntax_bound (src H)) G A0);pose proof (here ctx A0) as prev end.
 eapply (ArithmeticFusedRankOneBeta.reset _ (ArithmeticTypedSingleSetup.up_parameters 2 H) (up_parameters 2 J) _ _ _ _ (up 2 X) _ _ Zero (Var 0));
 [pose proof (mv _ M) as z;rewrite ArithmeticTypedSingleSetup.conditions_rename in z;exact z|
 pose proof (mv _ MJ) as z;rewrite conditions_rename in z;exact z|pose proof (mv _ Pay) as z;rewrite ArithmeticFusedRankOneBeta.room_ren in z;exact z|get prev|get prev].
Qed.
Definition advance_point G O H n D A t X Z u A' t' X' Z' u' b j (W:transition G O H n D A t X Z u A' t' X' Z' u')
 (S:derives G (point O n D A t X Z u b j)):derives G (state H n D A' t' X' Z' u').
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ (new_model W))) as mj.
 pose proof (ArithmeticFusedRankOneBeta.reset G O (src H) n D A t X Z u Zero j (old_model W) mj (allowance W) ltac:(get S) ltac:(get S)) as prev.
 pose proof (normal_result _ _ _ _ _ _ _ _ _ mj prev (applied W)) as no.
 pose proof (ArithmeticFusedReturnedReset.previous G O (src H) n D A t X Z u Zero j A' t' X' Z' b j (old_model W) mj (allowance W)
 ltac:(get S) ltac:(get S) ltac:(get S) ltac:(get S) (applied W) (function_type W)) as origin.
 eapply ArithmeticFusedSpineCertificate.from_origin;[constructor;[exact (new_model W)|exact (function_type W)|exact no|exact (argument_type W)|exact (argument_normal W)]| |exact origin].
 pose proof (and_left _ _ _ S) as lower;get lower.
Qed.
Theorem advance G O H n D A t X Z u A' t' X' Z' u' (W:transition G O H n D A t X Z u A' t' X' Z' u')
 (S:derives G (state O n D A t X Z u)):derives G (state H n D A' t' X' Z' u').
Proof.
 eapply (eliminate 2 (syntax_bound (src O)));[|exact S];unfold raise;rewrite ArithmeticFusedSpineCertificate.state_ren.
 match goal with |-derives (?A0::?ctx) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (syntax_bound (src O)) G A0) end.
 eapply advance_point;[exact (transfer _ _ _ mv _ _ _ _ _ _ _ _ _ _ _ _ _ _ W)|apply here].
Qed.
End ArithmeticFusedSpineProgress.
Print Assumptions ArithmeticFusedSpineProgress.complete.
Print Assumptions ArithmeticFusedSpineProgress.advance.
