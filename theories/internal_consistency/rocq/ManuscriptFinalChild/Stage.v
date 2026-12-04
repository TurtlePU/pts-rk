(** Pay the actual child digit from both directions in the original trace.
    The lower allowance is measured from the source formation checker. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptWholePair Require Walk Schema Children Request.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require TraceEntry Formation Resources.
From ManuscriptPassSize Require PhaseDigit SourcePhases SourceSlots.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticTowerRowSyntax
 ArithmeticCallBounds ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation ArithmeticSuccessorDeductions
 ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation advance := ArithmeticTowerFixedIteration.advance.
Local Abbreviation t := Schema.trace.
Definition base (v:env) := SourcePhases.typing_base(v 15)(v 10)(v 8).
Definition pos (v:env) p := SourcePhases.typing(base v)(Succ p).
Lemma pos_ren v p f : rn f(pos v p)=pos(act f v)(rn f p).
Proof. unfold pos,base,SourcePhases.typing,SourcePhases.typing_base,SourcePhases.comparison,
 SourcePhases.compare_base,SourcePhases.twice,SourceSlots.source,SourceSlots.block,TraceWindow.source_levels.
 cbn [rename_term];rewrite !ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma stage_ren v p z f : rename_formula f(Request.stage v p z)=Request.stage(act f v)(rn f p)(rn f z).
Proof. unfold Request.stage;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename;f_equal;apply pos_ren. Qed.
Lemma advance_le k G a b (order:le G a b):le G(advance k a)(advance k b).
Proof. induction k;[exact order|apply ArithmeticSuccessorDeductions.successor_monotone,IHk]. Qed.
Lemma from_source G v p k (fee:k<=2^14):le G(advance k(Formation.stop v))(pos v p).
Proof.
 pose(a:=base v).
 assert(start:le G(Formation.stop v)(SourcePhases.typing a Zero)).
 { do 2 (eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right]).
   apply ArithmeticAdditionCancellation.extend_right. }
 eapply transitive;[apply advance_le,start|].
 eapply transitive;[exact(PhaseDigit.distance G a Zero k fee)|].
 apply PhaseDigit.ordered,ArithmeticSuccessorDeductions.successor_monotone,zero.
Qed.
Lemma choose G v c p y k Z (fee:k<=2^14)(entry:derives G(TraceEntry.entry v))
 (root:le G c(v 8))(strict:le G(Succ p)c)(parent:derives G(Request.stage v c y))
 (use:forall J f,mv G J f->forall z,derives J(Request.stage(act f v)(rn f p)z)->
  le J(it k(rn f(v 0)))z->le J(it k z)(rn f y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(frame:=and_left _ _ _ entry).
 pose(tower:=Resources.tower _ _ (and_left _ _ _(and_right _ _ _ entry))).
 pose(mark:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 assert(last:le G(pos v c)(v 11)).
 { apply(PhaseDigit.typing_fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
   apply ArithmeticSuccessorDeductions.successor_monotone,root. }
 pose(dec:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ strict).
 assert(fit:le G(pos v p)(v 11)).
 { eapply transitive;[|exact last];apply PhaseDigit.ordered,ArithmeticSuccessorDeductions.successor_monotone.
   exact(ArithmeticCallBounds.forget_successor _ _ _ strict). }
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (pos v p) _ tower fit).
 intros J f z m _ picked;rewrite pos_ren in picked.
 pose proof(m _ tower)as sg;rewrite ArithmeticTowerRowSyntax.segment_rename in sg.
 pose proof(m _ parent)as pd;rewrite stage_ren in pd.
 pose proof(m _ mark)as src;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,Formation.stop_ren in src.
 pose proof(m _ fit)as f1;pose proof(m _ last)as f2;cbn [rename_formula]in f1,f2;rewrite pos_ren in f1,f2.
 eapply(use J f m z picked).
 - exact(ArithmeticSourceWindowBudget.repeated k J _ _ _ _ _ _ _ _ sg(from_source J(act f v)(rn f p)k fee)f1 src picked).
 - exact(PhaseDigit.reserve _ _ _ _ _ _ _ _ _ _ k fee sg (m _ dec) f2 picked pd).
Qed.
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Theorem at_port G e c v k a b i j x l fee Z(edge:Children.port k i j x l)(allowed:fee<=2^14)
 (world:Schema.world G e)(site:Walk.site G e c v k a b)(req:derives G(Request.inputs(t e)(e 1)c v))
 (use:forall J f,mv G J f->forall z,derives J(Request.stage(act f(t e))(rn f(SelectedNode.subtree k b i))z)->
  le J(it fee(rn f(t e 0)))z->le J(it fee z)(rn f(v 22))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(ent:=Agreement.entry _ _ _ world).
 pose(source:=and_left _ _ _ req).
 pose(old:=Payment.within _ _ _ _ _ 0(and_left _ _ _ source)).
 pose(occ:=and_left _ _ _(and_right _ _ _ source)).
 pose(top:=and_left _ _ _(and_left _ _ _(and_right _ _ _(and_left _ _ _ ent)))).
 pose(root:=PhysicalOccurrence.below_root _ _ _ _ (Payment.within _ _ _ _ _ 0 top) old occ).
 pose(child:=Children.at_slot G (t e 20)(t e 8)c k b i ltac:(destruct edge;cbn;lia)(SelectedNode.root site)(occ,old)).
 pose(funds:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ req)))).
 exact(choose _ _ _ _ _ _ _ allowed ent root(and_right _ _ _ child)(and_left _ _ _ funds)use).
Qed.
Print Assumptions at_port.
