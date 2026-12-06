(** The selected variable borrows the fixed operand. The only fresh tape
    starts at depth zero in the context just written by the context child. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppTips CutAppBase CutBranches CutPlan CutCodomain CutRequests CutAppDescent CutBinder.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Borrow.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedVariable Require ContextChild.
From ManuscriptCutOffset Require Bank Price.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticClauseRenaming ArithmeticOrderDeductions ArithmeticInductionSyntax
 ArithmeticEquality ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds ArithmeticTableAppend
 ArithmeticOffsetShiftProgram ArithmeticCallSyntax ArithmeticTypedVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation offset e k m t u:=(ArithmeticOffsetShiftProgram.fact(e 20)(Succ(e 19))k m t u).
Definition target (req:bool->formula) mode e tape j ctx:=RoundLogic.call(req mode)
 [shift_term tape;shift_term j;Var 0;shift_term ctx](mapped shift_term e).
Lemma target_at (req:bool->formula) mode e tape j ctx y:inst y(target req mode e tape j ctx)=
 CutRequests.match_frame req mode e tape j y ctx.
Proof.
 unfold target,inst,CutRequests.match_frame;rewrite RoundLogic.call_sub;cbn [map subst_term replace_zero];
 rewrite !ArithmeticEquality.instantiate_shift_term;apply RoundLogic.call_ext;intro i;apply ArithmeticEquality.instantiate_shift_term.
Qed.
Lemma retarget G req mode e tape j ctx x y (eq:derives G(Eq x y))
 (h:derives G(CutRequests.match_frame req mode e tape j x ctx)):
 derives G(CutRequests.match_frame req mode e tape j y ctx).
Proof. pose proof(eq_subst G x y(target req mode e tape j ctx)eq)as step;
 rewrite !target_at in step;exact(step h). Qed.
Lemma images G e (fees:derives G(Fees.conditions e)):le G(e 19)(e 7).
Proof. eapply left_equality;[apply ArithmeticEquality.symmetry;exact(and_right _ _ _(and_right _ _ _ fees))|].
 eapply transitive;[apply Price.images|eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone _ 1024);vm_compute;lia|exact(and_left _ _ _ fees)]].
Qed.
Lemma paid_tape G e w T seed
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))(fees:derives G(Fees.conditions e))
 (tr:derives G(CutFrames.traces true e w T seed))(crossed:le G(w 5)(e 1)):le G(Borrow.tape e w)(e 0).
Proof.
 pose(g:=and_right _ _ _ geo);pose(eq:=and_left _ _ _(and_right _ _ _ g)).
 pose(src:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)eq(and_left _ _ _(and_right _ _ _(and_right _ _ _ setup)))).
 pose(bounds:=fst(CutCodomain.label_fields _ _ _ _ _ _ _ _ src)).
 pose(cert:=CutAppTips.certified _ true _ _ _ _ geo setup tr);pose(wb:=ContextChild.width _ _ geo).
 pose(borrowed:=fun i=>nth i[e 12;e 13;w 2;w 3;w 5]Zero).
 assert(word:le G(CutBinder.donor_base e w(w 5))(CutSpine.word e)).
 { apply(CutAppDescent.tip_paid G e borrowed);intros [|[|[|[|[|i]]]]] idx;try lia.
   3:exact(CutAppBase.field _ _ w 2 ltac:(lia)cert).
   3:exact(CutAppBase.field _ _ w 3 ltac:(lia)cert).
   all:eapply transitive;[|exact wb];first[exact(fst bounds)|exact(snd bounds)|exact crossed]. }
 pose(x:=CutBinder.donor_base e w(w 5));pose(v:=fun i=>match i with 0=>CutSpine.word e|_=>x end).
 assert(fit:Workspace.small G v(CutSpine.word e))by(intros [|i];[apply reflexive|exact word]).
 pose(paid:=Workspace.pay G(ArithmeticTableAppend.append Zero(Succ(Var 0))Zero(Var 1))v _ ltac:(vm_compute;lia)fit).
 exact(transitive _ _ _ _ paid(ContextChild.floor _ _ 512 ltac:(lia) geo fees)).
Qed.
Lemma now G req mode e c j h y frame p A k
 (fit:CutRequests.fit G e(CutRequests.fields c j h y frame p A k))
 (link:derives G(CutRequests.match_frame req mode e frame j y A)):CutRequests.seek G req mode e c j h y p A k.
Proof.
 intros Z use;rewrite <-(ArithmeticInductionSyntax.rename_identity Z);apply(use G id frame).
 - intros F d;rewrite ArithmeticInductionSyntax.rename_identity;exact d.
 - intros i hi;unfold act;rewrite !ArithmeticClauseRenaming.term_identity;apply fit,hi.
 - unfold CutRequests.match_frame;rewrite !ArithmeticClauseRenaming.term_identity.
   rewrite (RoundLogic.call_ext _ _ _ e) by(intro;apply ArithmeticClauseRenaming.term_identity);exact link.
Qed.
(** The height premise is supplied at the use of the recursively written context. *)
Theorem from_link G e ctx y frame
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e))
 (link:derives G(CutRequests.match_frame Frame.rel false e frame(e 10)y ctx))
 (target_room:le G y(e 0))(tape_room:le G frame(e 0)):
 forall J f p k,mv G J f->derives J(CutState.stored(act f e)(rn f ctx)p k)->le J k(rn f(e 5))->
 CutRequests.seek J Frame.rel false(act f e)(rn f(e 9))(rn f(e 10))(rn f(e 11))(rn f y)p(rn f ctx)k.
Proof.
 pose(src:=and_left _ _ _(and_right _ _ _(and_right _ _ _ setup))).
 pose(eq:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo)))).
 pose(less:=transitive _ _ _ _ (ContextChild.width _ _ geo)(ContextChild.floor _ _ 0 ltac:(lia)geo fees)).
 pose(c:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 src)less).
 intros J f p k mv0 stored paid;pose(row:=and_left _ _ _(and_right _ _ _ stored)).
 apply(now _ Frame.rel false(act f e) _ _ _ _ (rn f frame)).
 - intros [|[|[|[|[|[|[|[|i]]]]]]]] hi;try lia;unfold CutRequests.fields;cbn[nth].
   all:first[exact(mv0 _ c)|exact(mv0 _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 src)less))|
      exact(mv0 _ (left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ eq)c))|
      exact(mv0 _ target_room)|exact(mv0 _ tape_room)|
      eapply right_equality;[exact(mv0 _ (ContextChild.same _ _ geo))|first[exact paid|exact(Workspace.field _ _ _ _ _ 0 row)|exact(Workspace.field _ _ _ _ _ 1 row)]]].
 - pose proof(mv0 _ link)as d;unfold CutRequests.match_frame in *;rewrite RoundLogic.call_ren in d;exact d.
Qed.
Print Assumptions from_link.
