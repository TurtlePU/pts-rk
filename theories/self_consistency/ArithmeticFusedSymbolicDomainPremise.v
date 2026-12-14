(** A retained link also exposes the earlier typing of its actual source
    annotation. Its readback and greedy sweep lead to the named output
    annotation at the unchanged substitution cutoff and source depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroHead ArithmeticFactTransport ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicSiteSuccessor ArithmeticCapturedBinderRead
 ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedSymbolicRecursiveBinder ArithmeticFusedSymbolicFixedCell ArithmeticFusedSymbolicPlateauSweep
 ArithmeticGuardedPlateauChildren ArithmeticGuardedPlateauSource ArithmeticGuardedPlateauDescent ArithmeticTypingRowDescent ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticCapturedBinderRows.
Module ArithmeticFusedSymbolicDomainPremise.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation state:=ArithmeticFusedSymbolicSite.state. Local Abbreviation link:=ArithmeticFusedSymbolicSiteStep.link. Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell.
Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation loc:=ArithmeticTypingRowDescent.result.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition selected G Q s p q a v X (mq:derives G (conditions Q))(site:derives G (state Q p q s))(edge:derives G (link Q s v a))
 (use:forall J f da,mv G J f->derives J (src (rename_parameters f Q)(rn f(v 15))(Succ(rn f(s 0)))(rn f(s 1))(rn f a)(srt da))->derives J (rename_formula f X)):derives G X.
Proof.
 pose (input:=and_left _ _ _ (and_right _ _ _ site)).
 pose (typed:=and_left _ _ _ (and_left _ _ _ input)). pose (normal:=and_right _ _ _ (and_left _ _ _ input)).
 assert (stamp:derives G (Eq(s 15)(Succ(v 15)))) by (apply symmetry;field edge).
 assert (shape:derives G (Eq(s 4)(lam a(v 4)))) by field edge.
 pose (rw:=ArithmeticFusedSymbolicSiteSuccessor.clock _ _ _ _ _ _ _ _ stamp input).
 assert (same:derives G (Eq (key (Succ(s 0))(s 1)(s 4)(s 5))(ArithmeticGuardedPlateauSource.code (Succ(s 0))(s 1)a(v 4)(s 5)))) by (eapply ArithmeticFactTransport.call_equal;eqs).
 assert (origin:derives G (ArithmeticGuardedPlateauSource.common Q (v 15)(Succ(s 0))(s 1)a(v 4)(s 5))).
 { eapply ArithmeticGuardedPlateauSource.descend;[eapply left_equality;[exact stamp|exact (and_left _ _ _ site)]|
 eapply left_equality;[apply successor;exact same|exact (and_left _ _ _ typed)]|eapply ArithmeticGuardedPlateauDescent.recurred;[exact same|exact (and_right _ _ _ rw)]]. }
 assert (body:derives G (nf Q (Succ(s 0))(lam a(v 4)))) by (eapply ArithmeticFactTransport.transport;[|exact normal];eqs).
 pose (na:=ArithmeticFusedZeroHead.first G Q ArithmeticBinaryConstructors.LamNode (Succ(s 0))a(v 4) mq body).
 eapply ArithmeticGuardedPlateauChildren.open0;[exact origin|];intros J f m table L A B da db trace sibling.
 pose (line:=ArithmeticGuardedPlateauChildren.annotation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sibling).
 pose (clock:=ArithmeticGuardedPlateauChildren.clock sibling). pose proof (m _ mq) as mm;rewrite conditions_rename in mm.
 pose (dt:=ArithmeticFusedSymbolicRecursiveTyping.original _ _ _ _ _ _ _ mm clock line).
 eapply (use J f da m);apply and_intro;[apply and_intro;[exact dt|pose proof (m _ na) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn;exact nn]|].
 eapply ArithmeticTypingRowDescent.introduce_point;[exact (ArithmeticGuardedPlateauChildren.table_room sibling)|exact (ArithmeticGuardedPlateauChildren.last_room sibling)|
 apply and_intro;[exact clock|exact (and_right _ _ _ line)]].
Qed.
Definition result G Q pass n k U a x h u u' r L (eq:derives G (Eq u u'))(c:derives G (cell Q pass n k U a x h u r L)):
 derives G (cell Q pass n k U a x h u' r L).
Proof. pose (raw:=and_left _ _ _ (and_right _ _ _ c)). apply and_intro;[exact (and_left _ _ _ c)|apply and_intro].
 - apply and_intro;[exact (and_left _ _ _ raw)|eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ raw)];eqs].
 - eapply (ArithmeticFusedSymbolicPlateauSweep.rename_history G pass n x x u u');[apply eq_reflexivity|exact eq|field c].
Defined.
Definition observed G Q pass mode n k U t a b x h u name value r H X (mq:derives G (conditions Q))
 (c:derives G (cell Q pass n k U t x h u r H))(lit:derives G (Eq t (ArithmeticCapturedBinderRead.binder mode a b)))
 (res:derives G (Eq u (ArithmeticCapturedBinderRead.binder mode name value)))
 (use:forall J f rx script L,mv G J f->derives J (cell (rename_parameters f Q)(ren f pass)(rn f n)(rn f k)(rn f U)(rn f a) rx script (rn f name)(rn f r)L)->
 derives J (Le (Succ script)(rn f h))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticFusedSymbolicFixedCell.descend;[exact mq|exact c|exact lit|]. intros J f p L C m kids.
 pose proof (m _ res) as eq;cbn [rename_formula] in eq;unfold ArithmeticCapturedBinderRead.binder in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose (head:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ kids))) eq).
 eapply (use J f (p 1)(p 3)L m);[eapply result;[exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ head)|field kids]|field kids].
Qed.
End ArithmeticFusedSymbolicDomainPremise.
Print Assumptions ArithmeticFusedSymbolicDomainPremise.selected.
Print Assumptions ArithmeticFusedSymbolicDomainPremise.observed.
