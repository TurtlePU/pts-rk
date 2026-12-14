(** The operator induction hypothesis contains the sort and the measured
    formation. Reopen its depth table and move the raw row to the donor digit. *)
From Stdlib Require Import Lia.
From SourceInduction Require OriginalPackets.
From ManuscriptFormationOperator Require Reserve Packet Carriers.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticBinaryConstructors.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort).

Theorem from_operator G W d C A B p Z (off:derives G(Reserve.typed W d C(pi A B)p))
 (use:forall J f,mv G J f->forall R V H rank,
   derives J(model(rn f W)R(Succ(rn f W)))->derives J(Depth.model V H)->le J V(rn f W)->
   derives J(MeasuredRow.pack(rn f W)R V H(tj(rn f d)(rn f C)(pi(rn f A)(rn f B))(sort rank))(rn f p))->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(OriginalPackets.at_model G W Z);intros J f R m _ raw.
 pose proof(m _ off)as offered;rewrite Reserve.moved in offered.
 eapply(Reserve.read _ _ _ _ _ _ _ offered);intros I g mg inner fee packet.
 pose(inner_room:=ArithmeticScopeCarrier.carrier_bound _ _ _ fee).
 eapply(Packet.read _ _ _ _ _ _ _ packet);intros L k mk a fits data.
 pose(dstmove:=ArithmeticSourceStageSelection.compose _ _ _ _ _ mg mk).
 pose(allmove:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m dstmove).
 pose proof(dstmove _ raw)as dst;rewrite model_rename in dst;cbn [rename_term]in dst;rewrite !ArithmeticEquality.rename_term_comp in dst.
 pose proof(mk _ inner_room)as paid;cbn [rename_formula]in paid;rewrite !ArithmeticEquality.rename_term_comp in paid.
 pose(src:=and_left _ _ _ data). pose(dim:=and_left _ _ _(and_right _ _ _ data)).
 pose(proof:=and_right _ _ _(and_right _ _ _ data)).
 pose(published:=Carriers.pack _ _ _ _ _ _ _ _ _ _ _ src dst dim dim
   (transitive _ _ _ _(fits 0 ltac:(lia))paid)(reflexive _ _)proof).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp;apply(use L _ allmove (rn (fun i=>k(g i))R)(a 2)(a 3)(a 4)dst dim).
 - exact(transitive _ _ _ _(fits 2 ltac:(lia))paid).
 - rewrite !ArithmeticEquality.rename_term_comp,ArithmeticBinaryConstructors.binary_rename in published;exact published.
Qed.
Print Assumptions from_operator.
