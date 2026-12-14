(** A successful rank-one singleton supplies its own final substitution
    and greedy observation in a fresh finite table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticAdditionOrder ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors
 ArithmeticFusedOuterPassSingleFrame ArithmeticFusedOuterPassSingle ArithmeticGuardedSweepSingleton ArithmeticTypedDestinationCarriers ArithmeticTypedSourceSubstitutionExposure
 ArithmeticProjectedRawInput ArithmeticFusedZeroFrameWitnesses ArithmeticFusedHigherSweepFresh ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.
Module ArithmeticFusedHigherJointWorker.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation sf:=ArithmeticFusedOuterPassSingleFrame.work.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac lift m e law:=let H:=fresh in pose proof (m _ e) as H;rewrite law in H;exact H.
Local Ltac move_worker m row:=let H:=fresh in pose proof (m _ row) as H;unfold sf in H;rewrite ArithmeticHereditaryFacts.fact_rename in H;exact H.
Definition normal G K n t y v (mk:derives G (conditions K))(ny:derives G (nf K n y))(row:derives G (sf K ArithmeticHereditaryProgram.SubstituteForm [one;Zero;n;t;y;v])):derives G (nf K n v).
Proof.
 pose (result:=ArithmeticHereditaryNormal.substitute_normal G K one Zero n t y v mk row ny).
 eapply ArithmeticFactTransport.transport;[|exact result];split;[apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition agree G K p n t y v b z (mk:derives G (conditions K))(mp:derives G (frame p))(nt:derives G (nf K (Succ n)t))(ny:derives G (nf K n y))
 (row:derives G (sf K ArithmeticHereditaryProgram.SubstituteForm [one;Zero;n;t;y;v]))(rw:derives G (raw p t y b))(step:derives G (actual p n b z)):derives G (Eq z v).
Proof.
 eapply (ArithmeticGuardedSweepSingleton.choose G K n t y);[exact mk|exact nt|exact ny|].
 intros J f m L I seed sy wk;pose (ml:=and_left _ _ _ seed);pose (id:=and_left _ _ _ (and_right _ _ _ seed)).
 pose proof (m _ mk) as k0;rewrite conditions_rename in k0.
 pose (op:=ArithmeticTypedDestinationCarriers.worker J (rename_parameters f K)L ArithmeticHereditaryProgram.SubstituteForm [one;Zero;rn f n;rn f t;rn f y;rn f v] k0 ml sy wk ltac:(move_worker m row)).
 pose (w:=ArithmeticTypedSourceSubstitutionExposure.replace _ _ _ _ _ _ _ _ _ _ _ (original_model _ _ ml)(worker_model _ _ ml) id op).
 cbn [rename_formula];eapply (ArithmeticFusedOuterPassSingle.at_rows J L L (ren f p)(rn f n) I (rn f y)(rn f t)(rn f b)(rn f v)(rn f z));
 [exact seed|exact ml|lift m mp frame_rename|lift m rw ArithmeticParallelPassViewSyntax.contracted_rename|lift m step actual_rename|exact w].
Qed.
Theorem choose G K n t y v Z (mk:derives G (conditions K))(nt:derives G (nf K (Succ n)t))(ny:derives G (nf K n y))(st:sc G (Succ n)t)(sy:sc G n y)
 (row:derives G (sf K ArithmeticHereditaryProgram.SubstituteForm [one;Zero;n;t;y;v]))
 (use:forall J f p b,mv G J f->derives J (frame p)->derives J (raw p (rn f t)(rn f y)b)->derives J (actual p (rn f n)b(rn f v))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedHigherSweepFresh.choose G n t y Z st sy);intros J f p b z m mp rw step.
 pose (eq:=agree J (rename_parameters f K)p (rn f n)(rn f t)(rn f y)(rn f v)b z ltac:(lift m mk conditions_rename)mp
 ltac:(lift m nt ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m ny ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(move_worker m row) rw step).
 eapply (use J f p b m mp rw);eapply ArithmeticFactTransport.transport;[|exact step];repeat first [split|apply eq_reflexivity|exact eq|exact tt].
Qed.
End ArithmeticFusedHigherJointWorker.
Print Assumptions ArithmeticFusedHigherJointWorker.choose.
