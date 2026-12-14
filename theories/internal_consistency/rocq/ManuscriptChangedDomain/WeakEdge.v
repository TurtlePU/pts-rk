(** Replay the actual domain equality on the borrowed weak tape, retaining its two endpoints and its classifier. *)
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
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation one:=(Succ Zero).

Definition wires (w:env) x x2 t y y2 u (i:nat) :=
 match i with 13=>x|14=>t|15=>x2|16=>y|17=>u|18=>y2|_=>w i end.
Theorem run G e w T seed n g c h x x2 t y y2 u p k m
 (j:=ej(w 0)(w 1)x x2 t)(out:=ej(w 2)(w 3)y y2 u)
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (fees:derives G(Fees.conditions e))(roots:derives G(Original.data e n g))
 (trace:derives G(CutFrames.traces false e w T seed))(count:le G(w 5)(e 1))
 (fits:forall i,i<13->le G(w i)(e 0))
 (num:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (xs:derives G(CutSpine.act_term false e(w 5)(w 4)x y))(other:derives G(CutSpine.act_term false e(w 5)(w 4)x2 y2))
 (ts:derives G(CutSpine.act_term false e(w 5)(w 4)t u))
 (label_width:le G out(e 0))(stored:derives G(CutState.stored e seed p k))(cap:le G(Add k h)(e 8)):
 derives G(CutState.answer e out(Add k h)).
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
 pose(w':=wires w x x2 t y y2 u).
 assert(wfit:forall i,i<19->le G(w' i)(e 0)).
 { intros i idx;destruct(lt_dec i 13)as[small|big].
   - do 13(destruct i as [|i];[apply fits;lia|]);lia.
   - do 13(destruct i as [|i];[lia|]);destruct i as [|[|[|[|[|[|i]]]]]];try lia;
       unfold w',wires;first[apply zero|eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 2 xs)|exact(Workspace.field _ _ _ _ _ 2 ts)|
        exact(Workspace.field _ _ _ _ _ 3 xs)|exact(Workspace.field _ _ _ _ _ 3 ts)|exact(Workspace.field _ _ _ _ _ 2 other)|exact(Workspace.field _ _ _ _ _ 3 other)]|exact offset]]. }
 assert(syn:derives G(CutFrames.syntax false e w' j out)).
 { apply or_right,or_right;repeat first[exact xs|exact other|exact ts|apply eq_reflexivity|apply and_intro]. }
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
 exact(CutWalk.run G Frame.rel(Inputs.ambient Var)false e v(Add k h)
   (CutCodomain.bounded_relation _ Frame.bounded_opened)(Dispatch.adapters Clauses.covered)ambient setup fit req).
Qed.
Print Assumptions run.
