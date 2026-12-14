(** The raised wire is the actual output of the physical offset. Recover its
    adjacent shift in a private checker and cancel the recorded substitution. *)
From Stdlib Require Import List.
From BinderConstruction Require Index Adjacent.
From SourceInduction Require OriginalPackets.
From ManuscriptAdjacentTransport Require Shift.
From ManuscriptShiftComparison Require Offset.
From ManuscriptChangedDomain Require Newest.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets Storage SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticModelCarrier
 ArithmeticNumericConstructors ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticTypedSourceTreeViews ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R := (fact R(Succ W)).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation rn := rename_term.
Local Abbreviation one := (Succ Zero).
Definition width W U:=Add(Offset.bill W)(Add U(invoke Natural[Zero;Zero])).
Lemma width_ren W U f:rn f(width W U)=width(rn f W)(rn f U).
Proof. unfold width;cbn [rename_term];rewrite Offset.bill_ren;reflexivity. Qed.

Theorem from_offset G W R H P S X K U T c d D x A n full marks raised out
 (src:derives G(raw W R))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (physical:derives G(raw P S))(offset:derives G(ArithmeticOffsetShiftProgram.model X S(Succ P)K(Succ X)))
 (observer:derives G(raw U T))(tree:derives G(row W R Tree[c;tj d D x A]))
 (level:derives G(row W R Natural[d;Succ n]))(tag:derives G(SubjectTags.row(Storage.ceiling W)H c full marks))
 (edge:derives G(ArithmeticOffsetShiftProgram.fact K(Succ X)one one full raised))
 (cut:derives G(row U T Substitute[Zero;Newest.fresh;raised;out])):derives G(Eq out full).
Proof.
 eapply(OriginalPackets.at_model G(width W U));intros J f M m _ common;rewrite width_ren in common.
 pose proof(m _ src)as old;pose proof(m _ physical)as phys;pose proof(m _ observer)as small;
 rewrite model_rename in old,phys,small.
 pose proof(m _ tree)as tr;pose proof(m _ level)as dn;rewrite fact_rename in tr,dn;
 cbn [map rename_term]in tr;rewrite ArithmeticTypedSourceTreeViews.tj_rename in tr.
 pose proof(m _ tags)as tg;rewrite TagInductionRules.model_ren in tg.
 pose proof(m _ tag)as selected;unfold SubjectTags.row in selected;rewrite fact_rename in selected;
 cbn [map rename_term]in selected;rewrite TagPackets.ceiling_ren in selected.
 pose proof(m _ offset)as graph;rewrite ArithmeticOffsetShiftProgram.model_rename in graph.
 pose proof(m _ edge)as path;rewrite ArithmeticOffsetShiftProgram.fact_rename in path.
 pose proof(m _ cut)as sub;rewrite fact_rename in sub.
 pose(room:=ArithmeticDigitBounds.extend_left J(Offset.bill(rn f W))(Add(rn f U)(invoke Natural[Zero;Zero]))).
 pose(sh:=Shift.at_depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   old tg phys graph common(ArithmeticAdditionCancellation.extend_right _ _ _)tr dn selected
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero J(rn f n)))path).
 pose(inc:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right J(rn f U)(invoke Natural[Zero;Zero]))room).
 pose(num:=ArithmeticNumericConstructors.zero _ _ _ common
   (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _)room)).
 exact(Adjacent.cancel _ _ _ Zero Newest.fresh(rn f full)(rn f raised)(rn f out)common
   (Index.put _ _ _ _ _ _ (eq_reflexivity _ _)num)sh
   (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc small common sub)).
Qed.
Print Assumptions from_offset.
