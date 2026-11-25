(** Open the retained part of a concrete return link. Its source clock
    chooses both earlier typings, and the source sweeps and captured
    readbacks select the same operational children and substituted terms. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticGuardedMixedChain ArithmeticGuardedMixedCharge ArithmeticGuardedReturnClock
 ArithmeticGuardedPlateauChildren ArithmeticGuardedPlateauSource ArithmeticTypingRowDescent ArithmeticFusedSymbolicPlateauSourceSweep
 ArithmeticFusedSymbolicPlateauSweep ArithmeticFusedSymbolicPlateauReplay ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation
 ArithmeticCapturedLowerEntry ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticBinaryConstructors
 ArithmeticDomainSyntax ArithmeticEquality.
Module ArithmeticFusedSymbolicPlateauEdge.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation replay:=ArithmeticFusedSymbolicPlateauReplay.replay.
Local Abbreviation loc:=ArithmeticFusedSymbolicPlateauReplay.place. Local Abbreviation aligned:=ArithmeticFusedSymbolicPlateauSweep.aligned.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation link:=ArithmeticGuardedMixedChain.link.
Section Actual.
Context (G:list formula)(k l i j:term)(e:link G k l i j).
Let Q:=ArithmeticGuardedMixedChain.target _ _ _ _ _ e. Let s:=ArithmeticGuardedMixedChain.new _ _ _ _ _ e.
Let h:=ArithmeticGuardedMixedChain.trace1 _ _ _ _ _ e. Let d:=ArithmeticGuardedMixedChain.type_trace1 _ _ _ _ _ e.
Let t:=ArithmeticGuardedMixedChain.body1 _ _ _ _ _ e. Let b:=ArithmeticGuardedMixedChain.child _ _ _ _ _ e.
Let ann:=ArithmeticGuardedMixedChain.ann _ _ _ _ _ e. Let name:=ArithmeticGuardedMixedChain.domain _ _ _ _ _ e.
Let result:=ArithmeticGuardedMixedChain.returned _ _ _ _ _ e.
Context (src:nat->term)(rounds L C:term)(ms:derives G (frm src))
 (term:derives G (next src (s 0)t(s 2)L rounds (s 5)))(ty:derives G (next src (s 0)(s 4)(s 2)C rounds (s 6)))
 (literal:ArithmeticGuardedMixedChain.charged _ _ _ _ _ e=false).
Definition branch stamp X:=forall J f A B db left right a0 b0 p q,mv G J f->derives J (frm left)->derives J (frm right)->
 derives J (loc (rename_parameters f Q)(rn f stamp)(Succ(rn f(s 0)))(xt(rn f(s 1))(rn f(s 3)))A(rn f b)B db)->
 replay J (rename_parameters f Q)(rn f(s 0))Zero(rn f(s 2))(rn f b)B(rn f(s 5))(rn f(s 6))(rn f name)(rn f result)(rn f h)(rn f d)p q->
 derives J (aligned a0 b0 p q left right (rn f(s 0))(rn f rounds)(rn f name)(rn f result))->derives J (rename_formula f X).
Definition opened stamp X (old:derives G (ArithmeticGuardedPlateauSource.common Q stamp (Succ(s 0))(xt(s 1)(s 3)) ann b (s 4)))
 (go:branch stamp X):derives G X.
Proof.
 eapply ArithmeticGuardedPlateauChildren.open0;[exact old|];intros J f m tab last A B a db cert sibling.
 pose proof (m _ (ArithmeticGuardedMixedChain.checked _ _ _ _ _ e)) as mq;rewrite conditions_rename in mq.
 pose proof (m _ (ArithmeticGuardedMixedChain.second _ _ _ _ _ e)) as physical;rewrite ArithmeticCapturedLowerEntry.row_ren in physical.
 pose proof (ArithmeticGuardedMixedChain.shape _ _ _ _ _ e) as shp;rewrite literal in shp.
 pose proof (m _ (and_left _ _ _ shp)) as st;cbn [rename_formula] in st;rewrite ArithmeticBinaryConstructors.binary_rename in st.
 pose proof (m _ (ArithmeticGuardedMixedChain.result_eq _ _ _ _ _ e)) as out;cbn [rename_formula] in out;rewrite ArithmeticBinaryConstructors.binary_rename in out.
 pose proof (m _ ms) as fs;rewrite ArithmeticParallelPassObservation.frame_rename in fs.
 pose proof (m _ term) as ts;rewrite ArithmeticTypedSourceParallelContractum.next_rename in ts.
 pose proof (m _ ty) as cs;rewrite ArithmeticTypedSourceParallelContractum.next_rename in cs.
 cbn [rename_term] in sibling;rewrite ArithmeticBinaryConstructors.binary_rename in sibling.
 eapply (ArithmeticFusedSymbolicPlateauSourceSweep.at_earlier J (rename_parameters f Q)(ren f src)(ren f s)
 (rn f t)(rn f (ArithmeticGuardedMixedChain.raw1 _ _ _ _ _ e))(rn f h)(rn f (ArithmeticGuardedMixedChain.raw_type1 _ _ _ _ _ e))(rn f d)(rn f stamp)(rn f ann)(rn f b)
 A B a db cert tab last (rn f name)(rn f result)(rn f rounds)(rn f L)(rn f C));[exact mq|exact fs|exact physical|exact st|exact out|exact sibling|exact ts|exact cs|].
 intros K g left right a0 b0 p q move l0 r0 here0 re sw.
 unfold ren in here0,re,sw. rewrite ArithmeticCapturedBetaEndpoint.model_comp in here0,re. repeat rewrite ArithmeticEquality.rename_term_comp in here0.
 repeat rewrite ArithmeticEquality.rename_term_comp in re. repeat rewrite ArithmeticEquality.rename_term_comp in sw.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;exact (go K (fun i=>g(f i))(rn g A)(rn g B)(rn g db) left right a0 b0 p q
 (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) l0 r0 here0 re sw).
Defined.
Definition at_clock stamp X (fit:derives G (Le (Succ stamp)(low Q))) (seen:derives G (ArithmeticGuardedReturnClock.guard _ _ _ _ _ e stamp))
 (go:branch stamp X):derives G X.
Proof.
 pose (obs:=ArithmeticGuardedReturnClock.select _ _ _ _ _ e stamp (low Q) fit (reflexive _ _) seen).
 pose proof (and_right _ _ _ (and_right _ _ _ obs)) as earlier;unfold ArithmeticGuardedReturnClock.next_source in earlier;rewrite literal in earlier.
 exact (opened _ _ earlier go).
Defined.
Definition initial X (go:branch (normal_bound Q) X):derives G X.
Proof.
 pose (obs:=ArithmeticGuardedReturnClock.initial _ _ _ _ _ e (low Q) (reflexive _ _)).
 pose proof (and_right _ _ _ (and_right _ _ _ obs)) as earlier;unfold ArithmeticGuardedReturnClock.next_source in earlier;rewrite literal in earlier.
 exact (opened _ _ earlier go).
Defined.
End Actual.
End ArithmeticFusedSymbolicPlateauEdge.
Print Assumptions ArithmeticFusedSymbolicPlateauEdge.at_clock.
Print Assumptions ArithmeticFusedSymbolicPlateauEdge.initial.
