(** The earlier source typing entries, the two strictly shorter ReadN
    scripts, and the two projected source sweeps are available at one
    retained-lambda occurrence. Both sweeps keep the original round count. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticGuardedPlateauChildren ArithmeticCapturedLowerEntry ArithmeticCapturedContractumReadback ArithmeticFusedSymbolicPlateauReplay
 ArithmeticFusedSymbolicPlateauSweep ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax.
Module ArithmeticFusedSymbolicPlateauSourceSweep.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation replay:=ArithmeticFusedSymbolicPlateauReplay.replay.
Local Abbreviation loc:=ArithmeticFusedSymbolicPlateauReplay.place. Local Abbreviation aligned:=ArithmeticFusedSymbolicPlateauSweep.aligned.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation xt:=(binary GExtend). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Ltac fields:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition at_earlier G Q src (s:nat->term) t x h y j stamp ann b A B a db cert table last name result rounds L C X
 (mq:derives G (conditions Q))(ms:derives G (frm src))(rw:derives G (row Q s t x h y j))
 (literal:derives G (Eq t (lam ann b)))(out:derives G (Eq (s 5)(lam name result)))
 (siblings:ArithmeticGuardedPlateauChildren.siblings G Q stamp (Succ(s 0))(xt(s 1)(s 3)) ann b (s 4) table last A B a db cert)
 (lhs:derives G (next src (s 0) t (s 2)L rounds (s 5)))(rhs:derives G (next src (s 0)(s 4)(s 2)C rounds (s 6)))
 (use:forall J f left right a0 b0 p q,mv G J f->derives J (frm left)->derives J (frm right)->
 derives J (loc (rename_parameters f Q)(rn f stamp)(Succ(rn f(s 0)))(xt(rn f(s 1))(rn f(s 3)))(rn f A)(rn f b)(rn f B)(rn f db))->
 replay J (rename_parameters f Q)(rn f(s 0))Zero(rn f(s 2))(rn f b)(rn f B)(rn f(s 5))(rn f(s 6))(rn f name)(rn f result)(rn f h)(rn f j)p q->
 derives J (aligned a0 b0 p q left right (rn f(s 0))(rn f rounds)(rn f name)(rn f result))->derives J (rename_formula f X)):derives G X.
Proof.
 pose (form:=symmetry _ _ _ (ArithmeticGuardedPlateauChildren.classification _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ siblings)).
 pose (typed:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rw)))).
 assert (ret:derives G (ty Q (Succ(s 0))(xt(s 1)(s 3)) t (pi A B))) by (eapply ArithmeticFactTransport.transport;[|exact typed];fields).
 pose (dt:=ArithmeticCapturedContractumReadback.body_typed _ _ _ _ _ _ _ _ _ mq
 (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rw)))) ret literal).
 assert (st:derives G (Eq t (lam A b))) by (eapply transitivity;[exact literal|apply ArithmeticBinaryConstructors.binary_equal;[exact (and_left _ _ _ dt)|apply eq_reflexivity]]).
 eapply (ArithmeticFusedSymbolicPlateauReplay.at_earlier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq rw literal out siblings).
 intros J f p q m place trace.
 pose proof (m _ mq) as qm;rewrite conditions_rename in qm. pose proof (m _ ms) as sm;rewrite ArithmeticParallelPassObservation.frame_rename in sm.
 pose proof (m _ st) as sk;cbn [rename_formula] in sk;rewrite ArithmeticBinaryConstructors.binary_rename in sk.
 pose proof (m _ form) as fk;cbn [rename_formula] in fk;rewrite ArithmeticBinaryConstructors.binary_rename in fk.
 pose proof (m _ lhs) as lp;rewrite ArithmeticTypedSourceParallelContractum.next_rename in lp. pose proof (m _ rhs) as rp;rewrite ArithmeticTypedSourceParallelContractum.next_rename in rp.
 eapply ArithmeticFusedSymbolicPlateauSweep.from_source;[exact qm|exact sm|exact sk|exact fk|exact lp|exact rp|exact trace|].
 intros K g left right a0 b0 u l0 r0 pair.
 pose proof (u _ place) as deeper;rewrite ArithmeticFusedSymbolicPlateauReplay.place_ren in deeper;cbn [rename_term] in deeper.
 rewrite ArithmeticBinaryConstructors.binary_rename in deeper.
 pose proof (ArithmeticFusedSymbolicPlateauSweep.raised _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u trace) as re.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in deeper,re. repeat rewrite ArithmeticEquality.rename_term_comp in deeper. repeat rewrite ArithmeticEquality.rename_term_comp in re. repeat rewrite ArithmeticEquality.rename_term_comp in pair.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use K (fun i=>g(f i)) left right a0 b0 (ren g p)(ren g q) (ArithmeticSourceStageSelection.compose _ _ _ _ _ m u));
 [exact l0|exact r0|exact deeper|exact re|exact pair].
Defined.
End ArithmeticFusedSymbolicPlateauSourceSweep.
Print Assumptions ArithmeticFusedSymbolicPlateauSourceSweep.at_earlier.
