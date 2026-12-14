(** Insertion below one retained source declaration.  The borrowed prefix
    identifies the inserted declaration; a new digit retains the old one. *)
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

Definition live e a T := CutBinder.live e T one a (fun _=>Zero).
Definition child e a T dd A sh := CutAppDescent.below(live e a T)(e 15)dd one A sh.
Definition tape e a T dd A sh := CutAppDescent.next_tape e(live e a T)(Borrow.tape e a)(e 15)dd one A sh.

Theorem cross G e n dd A sh AC C
 (a:=Prefix.next e dd sh AC C)(T:=Prefix.tape e dd sh AC C)(seed:=cj(e 15)(ext(e 13)C))
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (layout:derives G(Frame.layout true e a T(cj dd(ext(ext(e 13)(e 14))AC))seed(CutCodomain.context e)))
 (onefit:le G one(e 1))(basefit:forall i,i<5->le G(nth i[e 12;e 13;e 15;ext(e 13)C;one]Zero)(e 7))
 (code:le G(e 15)(e 1))(old_context:le G(ext(e 13)A)(e 1))
 (num:derives G(row e Natural[e 12;n]))(sn:derives G(row e Natural[e 15;Succ n]))
 (ssn:derives G(row e Natural[dd;Succ(Succ n)]))
 (action:derives G(CutSpine.act_term false e Zero one A sh))
 (nb:le G n(e 7))(sb:le G(Succ n)(e 7))(ddfit:le G dd(e 7))(extended:le G(ext(ext(e 13)C)sh)(e 7)):
 derives G(CutFrames.traces false e(child e a T dd A sh)(tape e a T dd A sh)seed).
Proof.
 pose(history:=and_right _ _ _(and_left _ _ _(and_left _ _ _ layout))).
 pose(base:=fun i=>nth i[e 12;e 13;e 15;ext(e 13)C;one]Zero).
 pose(word:=CutAppDescent.tip_paid G e base basefit).
 assert(trace:derives G(CutFrames.traces false e(live e a T)(Borrow.tape e a)seed)).
 { exact(and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _ onefit(and_intro _ _ _ history(CutSpine.begin_path _ false _ _ word)))). }
 exact(Descent.descend G false e(live e a T)(Borrow.tape e a)seed n(Succ n)(e 15)dd one A sh
  geo setup trace code old_context num sn sn ssn action(eq_reflexivity _ _)nb sb ddfit extended(basefit 4 ltac:(lia))).
Qed.

Definition wires (w:env) x t y u (i:nat) :=
 match i with 13=>x|14=>t|15=>Zero|16=>y|17=>u|18=>Zero|_=>w i end.
Theorem run G e w T seed n g c h x t y u p k m
 (j:=tj(w 0)(w 1)x t)(out:=tj(w 2)(w 3)y u)
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (fees:derives G(Fees.conditions e))(roots:derives G(Original.data e n g))
 (trace:derives G(CutFrames.traces false e w T seed))(count:le G(w 5)(e 1))
 (fits:forall i,i<13->le G(w i)(e 0))
 (num:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (xs:derives G(CutSpine.act_term false e(w 5)(w 4)x y))(ts:derives G(CutSpine.act_term false e(w 5)(w 4)t u))
 (label_width:le G out(e 0))(stored:derives G(CutState.stored e seed p k))(cap:le G(Add k h)(e 8)):
 derives G(MeasuredRow.pack(e 5)(e 6)(e 3)(e 4)out(Add k h)).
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
 pose(w':=wires w x t y u).
 assert(wfit:forall i,i<19->le G(w' i)(e 0)).
 { intros i idx;destruct(lt_dec i 13)as[small|big].
   - do 13(destruct i as [|i];[apply fits;lia|]);lia.
   - do 13(destruct i as [|i];[lia|]);destruct i as [|[|[|[|[|[|i]]]]]];try lia;
       unfold w',wires;first[apply zero|eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 2 xs)|exact(Workspace.field _ _ _ _ _ 2 ts)|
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
 pose(answer:=CutWalk.run G Frame.rel(Inputs.ambient Var)false e v(Add k h)
   (CutCodomain.bounded_relation _ Frame.bounded_opened)(Dispatch.adapters Clauses.covered)ambient setup fit req).
 eapply(CutState.take G e out(Add k h)_ answer);intros J f q l move row0 limit;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ q l(and_left _ _ _(and_right _ _ _ row0))(and_right _ _ _(and_right _ _ _ row0))limit).
Qed.
Print Assumptions cross.
Print Assumptions run.
