(** At the deleted index the original context child is called first.
    Weakening then starts at that child's actual stored result. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedVariable Require View ContextChild Donor.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Borrow.
From ManuscriptFundedSource Require Fees.
From ManuscriptCutScope Require Tip.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppTips CutAppBase CutBranches CutPlan CutRequests RuleGraph ProductRows.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticCallArguments ArithmeticSubstitutionVariableValues
 ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Theorem from_offsets G (e v:env) s a ps w tape m
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e))
 (state:derives G(CutState.ready Frame.rel true e v s))(fields:forall i,i<19->le G(w i)(e 0))
 (trace:derives G(CutFrames.traces true e w tape(v 6)))
 (syntax:derives G(CutFrames.syntax true e w(RuleGraph.label RuleGraph.variable a)(v 3)))
 (num:derives G(fact(e 6)(Succ(e 5))Natural[w 2;m]))(ctx:derives G(fact(e 6)(Succ(e 5))Context[m;w 3]))
 (guard:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.variable a))(crossed:le G(w 5)(e 1))
 (chosen:derives G(Eq(a 5)(w 5)))
 (source:CutPlan.source_children G e v ps(RuleGraph.kids RuleGraph.variable a))
 (term_offset:derives G(CutSpine.act_term false e Zero(w 5)(e 16)(w 4)))
 (type_offset:derives G(CutSpine.act_term false e Zero(w 5)(e 14)(w 17))):
 CutPlan.plan G Frame.rel true e v s RuleGraph.variable a ps.
Proof.
 pose(images:=View.read _ true e w a _ syntax);pose(orig:=View.original _ _ _ a guard).
 pose(context_child:=ContextChild.port G true e v s w tape a _ m setup geo fees state fields trace crossed images num ctx
   (fst(source 0 ltac:(cbn;lia)))).
 pose(wq:=transitive _ _ _ _ (ContextChild.width _ _ geo)
  (transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 1024 G(e 7))(and_left _ _ _(and_right _ _ _ fees)))).
 pose(raw:=and_left _ _ _(and_right _ _ _ setup));pose(dst:=and_left _ _ _(and_left _ _ _ setup)).
 pose(index:=ArithmeticModelCarrier.original_fact G(e 1)(e 5)(e 2)(e 6)Natural[a 4;a 5]wq raw dst
  (and_left _ _ _(and_right _ _ _(and_right _ _ _ orig)))).
 pose(changed:=and_right _ _ _(and_right _ _ _(and_right _ _ _ images))).
 pose(sel:=ArithmeticSubstitutionVariableValues.selected_value G _ _ (w 5)(w 4)(a 4)(w 16)dst
   (two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)chosen index)(and_left _ _ _ changed)).
 pose(subject:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ sel)term_offset).
 pose(site:=and_intro _ _ _ (and_intro _ _ _ trace syntax)(Frame.validate G e(w 2)(w 3)m num ctx)).
 pose(small:=Donor.images _ _ fees);pose(cap:=ContextChild.floor _ _ 0 ltac:(lia)geo fees).
 pose(br:=Borrow.from_cut G e w tape _ _ _ (w 16)(w 17)geo setup site crossed
  (ContextChild.floor _ _ 261 ltac:(lia)geo fees)(transitive _ _ _ _ small cap)subject type_offset).
 pose(label_eq:=and_left _ _ _(and_right _ _ _(and_right _ _ _ images))).
 pose(link:=Donor.retarget G Frame.rel false e(Borrow.tape e w)(e 10)(cj(w 2)(w 3)) _ _
   (ArithmeticEquality.symmetry _ _ _ label_eq)br).
 pose(reg:=fun i=>nth i[w 2;w 3;w 16;w 17]Zero).
 pose(tip:=CutAppTips.certified _ true _ _ _ _ geo setup trace).
 assert(fit:Workspace.small G reg(e 7)).
 { intros [|[|[|[|i]]]];try(destruct i;apply zero).
   1,2:first[exact(CutAppBase.field _ _ w 2 ltac:(lia)tip)|exact(CutAppBase.field _ _ w 3 ltac:(lia)tip)].
   all:eapply transitive;[|exact small];first[exact(Workspace.field _ _ _ _ _ 3 subject)|exact(Workspace.field _ _ _ _ _ 3 type_offset)]. }
 pose(fee:=Workspace.pay G(tj(Var 0)(Var 1)(Var 2)(Var 3))reg(e 7) ltac:(vm_compute;lia)fit);rewrite ProductRows.tj_sub in fee.
 pose(target:=left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ label_eq)
   (transitive _ _ _ _ fee(ContextChild.floor _ _ 256 ltac:(lia)geo fees))).
 pose(tt:=Donor.paid_tape _ _ _ _ _ geo setup fees trace crossed).
 apply(CutPlan.Selected _ _ _ _ _ _ _ _ _ eq_refl eq_refl(cj(w 2)(w 3))).
 intros J f h mv0 lt dep;split;[exact(context_child J f h mv0 lt dep)|].
 pose proof(mv0 _ setup)as st;rewrite CutBranches.setup_ren in st.
 pose proof(mv0 _ geo)as gm;rewrite Tip.geometry_ren in gm.
 pose proof(mv0 _ fees)as fs;rewrite Fees.moved in fs.
 pose proof(mv0 _ link)as ln;unfold CutRequests.match_frame in ln;rewrite RoundLogic.call_ren in ln.
 exact(Donor.from_link J(act f e) _ _ _ st gm fs ln(mv0 _ target)(mv0 _ tt)).
Qed.
Print Assumptions from_offsets.
