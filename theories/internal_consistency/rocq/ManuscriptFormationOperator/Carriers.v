(** Carry literal raw and measured rows into a receiving stage.  Keep the
    selected proof key, its height and the original height allowance. *)
From Stdlib Require Import Lists.List.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity
 ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation values W R xs:=(ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R(Succ W)) xs).
Theorem guards G W R Q S k a (src:derives G(raw W R))(dst:derives G(raw Q S))(grow:le G W Q)
 (old:derives G(RuleGraph.guard W R k a)):derives G(RuleGraph.guard Q S k a).
Proof.
 pose(inc:=ArithmeticModelCarrier.original_included _ _ _ _ _ grow src dst).
 unfold RuleGraph.guard in *.
 match type of old with derives _ (ArithmeticClauseInvariant.values _ ?ts)=>generalize dependent old;generalize ts end;intro xs;induction xs as [|x xs ih];intros old.
 - exact old.
 - cbn [ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in old|-*.
   rewrite ArithmeticHornInstanceSyntax.predicate_inst in old|-*;apply and_intro;[apply and_intro|].
   + eapply transitive;[exact(and_left _ _ _(and_left _ _ _ old))|exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ grow)].
   + eapply ArithmeticPositiveMonotonicity.use_included;[exact inc|exact(and_left _ _ _(and_left _ _ _ old))|exact(and_right _ _ _(and_left _ _ _ old))].
   + exact(ih(and_right _ _ _ old)).
Qed.
Theorem height G V H X K p h (src:derives G(Depth.model V H))(dst:derives G(Depth.model X K))(grow:le G V X)
 (old:derives G(Depth.tree V H p h)):derives G(Depth.tree X K p h).
Proof.
 apply and_intro;[eapply transitive;[exact(and_left _ _ _ old)|apply ArithmeticSuccessorDeductions.successor_monotone,grow]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[|exact(and_left _ _ _ old)|exact(and_right _ _ _ old)].
 eapply(ArithmeticRelativeModelCarrier.included_models _ Depth.program V X Zero Zero Zero Zero H K);
 [exact grow|apply reflexive|unfold ArithmeticPositiveMonotonicity.included;apply all_intro,imp_intro,imp_intro,imp_intro,here|exact src|exact dst].
Qed.
Theorem pack G W R V H Q S X K j cap (src:derives G(raw W R))(dst:derives G(raw Q S))
 (dim:derives G(Depth.model V H))(target:derives G(Depth.model X K))(wq:le G W Q)(vx:le G V X)
 (old:derives G(MeasuredRow.pack W R V H j cap)):derives G(MeasuredRow.pack Q S X K j cap).
Proof.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ old);intros J f p h m row measured paid;rewrite MeasuredRow.ren.
 pose proof(m _ src)as s;rewrite model_rename in s.
 pose proof(m _ dst)as d;rewrite model_rename in d.
 pose proof(m _ dim)as a;rewrite Depth.model_ren in a.
 pose proof(m _ target)as b;rewrite Depth.model_ren in b.
 eapply MeasuredRow.put;[|exact(height _ _ _ _ _ _ _ a b(m _ vx)measured)|exact paid].
 eapply ArithmeticModelCarrier.original_fact;[exact(m _ wq)|exact s|exact d|exact row].
Qed.
Print Assumptions guards.
Print Assumptions height.
Print Assumptions pack.
