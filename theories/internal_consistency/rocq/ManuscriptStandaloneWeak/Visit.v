(** Execute the arbitrary original proof on the borrowed tape.  Its charge
    is the height of the actual extended context plus the input proof height. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticTableAppend ArithmeticTypedSourceTreeViews.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppDescent CutBinder CutCodomain CutRequests CutState CutCollect CutWalk MeasuredRow.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Borrow Original.
From ManuscriptFundedSource Require Fees Bill.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptStandaloneWeak Require Prefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y:=(derives G(Le x y)).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation ext:=(binary GExtend).

Theorem run G e n g dd t AC C B h p k
 (a:=Prefix.next e dd t AC C)(T:=Prefix.tape e dd t AC C)
 (seed:=cj(e 15)(ext(e 13)C))(out:=tj(e 15)(ext(e 13)C)t B)
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (fees:derives G(Fees.conditions e))(roots:derives G(Original.data e n g))
 (layout:derives G(Frame.layout true e a T(cj dd(ext(ext(e 13)(e 14))AC))seed(CutCodomain.context e)))
 (one:le G(Succ Zero)(e 1))
 (subject:derives G(CutSpine.act_term false e Zero(Succ Zero)(e 16)t))
 (family:derives G(CutSpine.act_term false e Zero(Succ Zero)(e 14)B))
 (ht:derives G(Depth.tree(e 3)(e 4)(e 9)h))
 (context_tree:derives G(row e Tree[p;seed]))(context_height:derives G(Depth.tree(e 3)(e 4)p k))
 (seedkey:le G p(CutSpine.word e))(bound:le G(Add k h)(e 8))
 (limits:forall i,i<5->le G(nth i[e 12;e 13;e 15;ext(e 13)C;Succ Zero]Zero)(e 7))
 (small_t:le G t(e 7))(small_B:le G B(e 7)):
 derives G(MeasuredRow.pack(e 5)(e 6)(e 3)(e 4)out(Add k h)).
Proof.
 pose(fund:=and_left _ _ _ setup);pose(source:=and_left _ _ _(and_right _ _ _(and_right _ _ _ setup))).
 pose(width:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))).
 pose(same:=and_left _ _ _(and_right _ _ _ geo)).
 pose(rawfloor:=and_left _ _ _(and_right _ _ _ fees)).
 pose(toQ:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))rawfloor).
 pose(bill:=Bill.paid G e geo fees).
 pose(offset:=transitive _ _ _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ bill))))toQ).
 assert(oq:le G(e 19)(e 0))by(eapply right_equality;[apply ArithmeticEquality.symmetry;exact same|exact offset]).
 pose(frame:=Borrow.from_cut G e a T _ _ _ t B geo setup layout one(and_left _ _ _ bill)oq subject family).
 pose(stored:=and_intro _ _ _ (GraftBudget.raw G _ k p seedkey)(and_intro _ _ _ context_tree context_height)).
 pose(cap:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ fund))))).
 pose(fitsQ:=transitive _ _ _ _ bound cap).
 pose(v:=CutRequests.fields(e 9)(e 10)h out(Borrow.tape e a)p seed k).
 assert(req:derives G(CutState.ready Frame.rel false e v(Add k h))).
 { exact(CutRequests.assembled _ _ false _ _ _ _ _ _ _ _ _ _ frame source ht stored(reflexive _ _)bound). }
 assert(tapeFits:le G(Borrow.tape e a)(e 5)).
 { pose(borrow:=fun i=>nth i[e 12;e 13;e 15;ext(e 13)C;Succ Zero]Zero).
   pose(w:=CutSpine.word e);pose(word:=CutAppDescent.tip_paid G e borrow limits).
   pose(args:=fun i=>match i with 0=>w|_=>CutSpine.tip borrow end).
   assert(fit:Workspace.small G args w)by(intros [|i];[apply reflexive|exact word]).
   pose(fee:=Workspace.pay G(ArithmeticTableAppend.append Zero(Succ(Var 0))Zero(Var 1))args w ltac:(vm_compute;lia)fit).
   eapply transitive;[exact fee|];eapply transitive;[|exact rawfloor].
   apply(ArithmeticTermTowerBounds.height_monotone 512 1024 ltac:(lia)). }
 assert(labelFits:le G out(e 5)).
 { pose(args:=fun i=>nth i[e 15;ext(e 13)C;t;B]Zero).
   assert(fit:Workspace.small G args(e 7)).
   { intros [|[|[|[|i]]]];first[exact(limits 2 ltac:(lia))|exact(limits 3 ltac:(lia))|exact small_t|exact small_B|destruct i;apply zero]. }
   eapply transitive;[exact(Workspace.pay G(tj(Var 0)(Var 1)(Var 2)(Var 3))args(e 7) ltac:(vm_compute;lia)fit)|].
   eapply transitive;[|exact rawfloor];apply ArithmeticTermTowerBounds.height_monotone;lia. }
 assert(fit:CutRequests.fit G e v).
 { intros i hi;eapply right_equality;[apply ArithmeticEquality.symmetry;exact same|].
   destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;unfold v,CutRequests.fields;cbn[nth].
   all:first[exact tapeFits|exact labelFits|exact(Workspace.field _ _ _ _ _ 0 context_tree)|exact(Workspace.field _ _ _ _ _ 1 context_tree)|
     exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G k h)fitsQ)|
     exact(transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G k h)fitsQ)|
     eapply transitive;[first[exact(Workspace.field _ _ _ _ _ 0 source)|exact(Workspace.field _ _ _ _ _ 1 source)]|exact(transitive _ _ _ _ width toQ)]]. }
 assert(ambient:derives G(subst_formula e(Inputs.ambient Var))).
 { rewrite Inputs.applied;exact(and_intro _ _ _ geo(and_intro _ _ _ fees(Inputs.put _ _ _ _ roots))). }
 pose(answer:=CutWalk.run G Frame.rel(Inputs.ambient Var)false e v(Add k h)
   (CutCodomain.bounded_relation _ Frame.bounded_opened)(Dispatch.adapters Clauses.covered)ambient setup fit req).
 eapply(CutState.take G e out(Add k h)_ answer);intros J f q l move row0 limit;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ q l(and_left _ _ _(and_right _ _ _ row0))(and_right _ _ _(and_right _ _ _ row0))limit).
Qed.
Print Assumptions run.
