(** Advance the seven digit streams at the selected application. Its own
    model bounds pay for both traces. For a literal return, the original
    earlier sibling rows replay to the observed lambda body and its
    classifier under one shifted substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticGuardedMixedChain ArithmeticGuardedMixedCharge ArithmeticGuardedCapturedStream ArithmeticGuardedReturnStream ArithmeticGuardedReturnClock
 ArithmeticGuardedPlateauSource ArithmeticGuardedPlateauChildren ArithmeticFusedSymbolicPlateauReplay ArithmeticCapturedLowerEntry ArithmeticCapturedBetaEndpoint
 ArithmeticTypingRowDescent ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticParallelPassObservation
 ArithmeticBinaryConstructors ArithmeticBoundedDigits.
Module ArithmeticGuardedCapturedAdvance.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend). Local Abbreviation lam:=(binary TLam).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation link:=ArithmeticGuardedMixedChain.link.
Local Abbreviation srow:=ArithmeticCapturedLowerEntry.row. Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation replay:=ArithmeticFusedSymbolicPlateauReplay.replay.
Local Abbreviation place:=ArithmeticFusedSymbolicPlateauReplay.place. Local Abbreviation dg:=ArithmeticBoundedDigits.digitF.
Local Abbreviation width:=ArithmeticGuardedReturnStream.width. Local Abbreviation room:=ArithmeticGuardedReturnStream.room.
Local Abbreviation progress:=ArithmeticGuardedReturnStream.progress. Local Abbreviation col:=ArithmeticGuardedReturnStream.column.
Section Literal.
Context (G:list formula) (Q:parameters) (s:nat->term) (c x h y j stamp ann b name result:term).
Definition branch X:=forall J f,mv G J f->forall A B db p q,
 derives J (place (rename_parameters f Q)(rn f stamp)(Succ(rn f(s 0)))(ext(rn f(s 1))(rn f(s 3))) A (rn f b) B db)->
 replay J (rename_parameters f Q)(rn f(s 0)) Zero (rn f(s 2))(rn f b) B (rn f(s 5))(rn f(s 6))(rn f name)(rn f result)(rn f h)(rn f j)p q->
 derives J (rename_formula f X).
Definition follow X (mq:derives G (conditions Q)) (r:derives G (srow Q s c x h y j))
 (literal:derives G (Eq c (lam ann b))) (out:derives G (Eq (s 5) (lam name result)))
 (earlier:derives G (ArithmeticGuardedPlateauSource.common Q stamp (Succ(s 0))(ext(s 1)(s 3)) ann b (s 4))) (go:branch X):derives G X.
Proof.
 eapply ArithmeticGuardedPlateauChildren.open0;[exact earlier|].
 intros J f move table last A B a db cert pair.
 pose proof (move _ mq) as mm;rewrite conditions_rename in mm.
 pose proof (move _ r) as rr;rewrite ArithmeticCapturedLowerEntry.row_ren in rr.
 pose proof (move _ literal) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 pose proof (move _ out) as ret;cbn [rename_formula] in ret;rewrite ArithmeticBinaryConstructors.binary_rename in ret.
 cbn [rename_term] in pair;rewrite ArithmeticBinaryConstructors.binary_rename in pair.
 eapply (ArithmeticFusedSymbolicPlateauReplay.at_earlier J (rename_parameters f Q)(act f s)(rn f c)(rn f x)(rn f h)(rn f y)(rn f j)
 (rn f stamp)(rn f ann)(rn f b) A B a db cert table last (rn f name)(rn f result) _ mm rr lit ret pair).
 intros K g p q moved loc step;pose proof (go K (fun i=>g(f i)) (ArithmeticSourceStageSelection.compose _ _ _ _ _ move moved)
 (rn g A)(rn g B)(rn g db) p q) as done.
 unfold act in loc,step;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in loc,step.
 repeat rewrite ArithmeticEquality.rename_term_comp in step;rewrite ArithmeticDomainSyntax.rename_formula_comp;exact (done loc step).
Defined.
End Literal.
Section Edge.
Context (G:list formula) (k l i j:term) (e:link G k l i j) (n D V u z limit p start pos:term).
Let cap:=Succ limit. Let Q:=ArithmeticGuardedMixedChain.target _ _ _ _ _ e. Let s:=ArithmeticGuardedMixedChain.new _ _ _ _ _ e.
Let c:=ArithmeticGuardedMixedChain.body1 _ _ _ _ _ e. Let b:=ArithmeticGuardedMixedChain.child _ _ _ _ _ e.
Let ann:=ArithmeticGuardedMixedChain.ann _ _ _ _ _ e. Let name:=ArithmeticGuardedMixedChain.domain _ _ _ _ _ e.
Let result:=ArithmeticGuardedMixedChain.returned _ _ _ _ _ e. Let h:=ArithmeticGuardedMixedChain.trace1 _ _ _ _ _ e.
Let d:=ArithmeticGuardedMixedChain.type_trace1 _ _ _ _ _ e. Let after:=ArithmeticGuardedReturnClock.after _ _ _ _ _ e p.
Context (ev:derives G (ArithmeticGuardedCapturedStream.evidence _ _ _ _ _ e n D V u z limit))
 (fit:derives G (Le (Succ p)(low Q))) (occ:derives G (ArithmeticGuardedReturnClock.guard _ _ _ _ _ e p)).
Let range:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ev)))).
Let normal_room:=and_left _ _ _ (and_right _ _ _ range).
Let hc:derives G (Le (low Q) cap):=ArithmeticSuccessorDeductions.successor_monotone G _ _ normal_room.
Let picked:=ArithmeticGuardedReturnClock.select _ _ _ _ _ e p cap fit hc occ.
Definition literal X (ch:ArithmeticGuardedMixedChain.charged _ _ _ _ _ e=false)
 (go:branch G Q s h d p b name result X):derives G X.
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ picked)) as earlier.
 unfold ArithmeticGuardedReturnClock.next_source in earlier;rewrite ch in earlier.
 pose proof (ArithmeticGuardedMixedChain.shape _ _ _ _ _ e) as shape;rewrite ch in shape.
 eapply follow;[exact (ArithmeticGuardedMixedChain.checked _ _ _ _ _ e)|exact (ArithmeticGuardedMixedChain.second _ _ _ _ _ e)|
 exact (and_left _ _ _ shape)|exact (ArithmeticGuardedMixedChain.result_eq _ _ _ _ _ e)|exact earlier|exact go].
Defined.
Context (old:derives G (progress cap start pos k i (Succ p))) (codes:col->term)
 (space:forall c,derives G (room (codes c) (width cap start) (Succ pos))).
Let pushed:=ArithmeticGuardedReturnStream.push _ cap start pos after _ _ _ _ e codes.
Let entry:=ArithmeticGuardedReturnStream.entry _ after _ _ _ _ e.
Definition append field:derives G (And (progress cap start (Succ pos) l j after)
 (And (room (pushed field) (width cap start) (Succ(Succ pos))) (dg (pushed field) (width cap start) (Succ pos) (entry field)))).
Proof.
 apply and_intro;[exact (ArithmeticGuardedReturnStream.advance _ _ _ _ _ _ _ _ _ _ e old (and_left _ _ _ picked))|].
 eapply ArithmeticGuardedReturnStream.append_at;[exact old|exact (and_left _ _ _ picked)|exact (and_left _ _ _ (and_right _ _ _ picked))|
 apply successor_right;exact (and_left _ _ _ range)|apply successor_right;exact normal_room|exact space].
Defined.
End Edge.
End ArithmeticGuardedCapturedAdvance.
Print Assumptions ArithmeticGuardedCapturedAdvance.literal.
Print Assumptions ArithmeticGuardedCapturedAdvance.append.
