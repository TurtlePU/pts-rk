(** Observe the full-wire offset on the actual weakened proof selected below a retained binder, at the same measured ceiling as Below.run. *)
From Stdlib Require Import List Lia Arith.Compare_dec.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppDescent CutBinder CutCodomain CutRequests CutState CutCollect CutWalk MeasuredRow.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedBinders Require Descent.
From ManuscriptFundedEntrance Require Borrow Original.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedSource Require Fees Bill.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptStandaloneWeak Require Prefix.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptMeasuredRebase Require Below.
From ManuscriptShiftHandler Require Handler.
From ManuscriptShiftInduction Require Walk Selected.
From ManuscriptShiftSchema Require Schema Models.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation one:=(Succ Zero).

Theorem at_trace G e w T seed n g c h x t y u p k m
 (j:=tj(w 0)(w 1)x t)(out:=tj(w 2)(w 3)y u)
 (observers:derives G(Models.models e))
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (fees:derives G(Fees.conditions e))(roots:derives G(Original.data e n g))
 (trace:derives G(CutFrames.traces false e w T seed))(count:le G(w 5)(e 1))
 (fits:forall i,i<13->le G(w i)(e 0))
 (num:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (xs:derives G(CutSpine.act_term false e(w 5)(w 4)x y))(ts:derives G(CutSpine.act_term false e(w 5)(w 4)t u))
 (label_width:le G out(e 0))(stored:derives G(CutState.stored e seed p k))(cap:le G(Add k h)(e 8)):
 derives G(Selected.answer Schema.K e c j out(Add k h)).
Proof.
 pose(eq:=and_left _ _ _(and_right _ _ _ geo)).
 pose(fund:=and_left _ _ _ setup).
 pose(rawfloor:=and_left _ _ _(and_right _ _ _ fees)).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))rawfloor).
 pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))).
 assert(tor:forall z,le G z(e 5)->le G z(e 0))by(intros z b;eapply right_equality;[apply ArithmeticEquality.symmetry;exact eq|exact b]).
 pose(troom:=tor _ (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 261 1024 ltac:(lia) G(e 7))rawfloor)).
 pose(tp:=Payment.tape _ false _ _ _ _ trace count wb troom).
 pose(bill:=Bill.paid G e geo fees).
 pose(offset:=tor _ (transitive _ _ _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ bill))))bq)).
 pose(w':=Below.wires w x t y u).
 assert(wfit:forall i,i<19->le G(w' i)(e 0)).
 { intros i idx;destruct(lt_dec i 13)as[small|big].
   - do 13(destruct i as [|i];[apply fits;lia|]);lia.
   - do 13(destruct i as [|i];[lia|]);destruct i as [|[|[|[|[|[|i]]]]]];try lia;
       unfold w',Below.wires;first[apply zero|eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 2 xs)|exact(Workspace.field _ _ _ _ _ 2 ts)|
        exact(Workspace.field _ _ _ _ _ 3 xs)|exact(Workspace.field _ _ _ _ _ 3 ts)]|exact offset]]. }
 assert(syn:derives G(CutFrames.syntax false e w' j out)).
 { apply or_right,or_left;repeat first[exact xs|exact ts|apply eq_reflexivity|apply and_intro]. }
 pose(frame:=Frame.request _ false _ w' T j out seed m wfit trace syn num ctx).
 pose(req:=CutRequests.assembled _ _ false _ _ _ _ _ _ _ _ _ _ frame src depth stored(reflexive _ _)cap).
 pose(v:=CutRequests.fields c j h out T p seed k).
 pose(fitsQ:=transitive _ _ _ _ cap(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ fund)))))).
 pose(tree:=and_left _ _ _(and_right _ _ _ stored)).
 assert(fit:CutRequests.fit G e v).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]] hi;try lia;unfold v,CutRequests.fields;cbn[nth].
   all:first[exact tp|exact label_width|apply tor;first[exact(Workspace.field _ _ _ _ _ 0 tree)|exact(Workspace.field _ _ _ _ _ 1 tree)|
   exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G k h)fitsQ)|
   exact(transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G k h)fitsQ)|
   eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 0 src)|exact(Workspace.field _ _ _ _ _ 1 src)]|exact(transitive _ _ _ _ wb bq)]]]. }
 assert(ambient:derives G(subst_formula e(Inputs.ambient Var))).
 { rewrite Inputs.applied;exact(and_intro _ _ _ geo(and_intro _ _ _ fees(Inputs.put _ _ _ _ roots))). }
 pose proof(ambient)as live;rewrite Inputs.applied in live.
 eapply(ManuscriptShiftInduction.Walk.run G Schema.K Models.X e v(Add k h) Schema.bounded_K Handler.all);try eassumption.
 rewrite Models.applied;exact observers.
Qed.
Print Assumptions at_trace.
