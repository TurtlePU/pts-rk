(** Start the joint induction on the original donor at a physical cut prefix. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticTableAppend ArithmeticTypedSourceTreeViews.
From ManuscriptFormationGraph Require CutAppBase CutFrames CutSpine CutAppDescent CutBinder CutCodomain CutRequests CutState CutCollect CutWalk MeasuredRow.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Borrow Original.
From ManuscriptFundedSource Require Fees Bill.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptShiftInduction Require Selected Walk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y:=(derives G(Le x y)).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation ext:=(binary GExtend).

Theorem run G K X e a T j target seed n g u A h p k
 (out:=tj(a 2)(a 3)u A)(base:=cj(a 2)(a 3))
 (small:bounded K)(observe:Walk.observations K X)(extra:derives G(subst_formula e X))
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (fees:derives G(Fees.conditions e))(roots:derives G(Original.data e n g))
 (layout:derives G(Frame.layout true e a T j target seed))(crossed:le G(a 5)(e 1))
 (subject:derives G(CutSpine.act_term false e Zero(a 5)(e 16)u))
 (family:derives G(CutSpine.act_term false e Zero(a 5)(e 14)A))
 (ht:derives G(Depth.tree(e 3)(e 4)(e 9)h))(stored:derives G(CutState.stored e base p k))
 (bound:le G(Add k h)(e 8)):
 derives G(Selected.answer K e(e 9)(e 10)out(Add k h)).
Proof.
 pose(fund:=and_left _ _ _ setup);pose(source:=and_left _ _ _(and_right _ _ _(and_right _ _ _ setup))).
 pose(width:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))).
 pose(same:=and_left _ _ _(and_right _ _ _ geo)).
 pose(rawfloor:=and_left _ _ _(and_right _ _ _ fees)).
 pose(toQ:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))rawfloor).
 pose(bill:=Bill.paid G e geo fees).
 pose(offset:=transitive _ _ _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ bill))))toQ).
 assert(oq:le G(e 19)(e 0))by(eapply right_equality;[apply ArithmeticEquality.symmetry;exact same|exact offset]).
 pose(frame:=Borrow.from_cut G e a T j target seed u A geo setup layout crossed(and_left _ _ _ bill)oq subject family).
 pose(context_tree:=and_left _ _ _(and_right _ _ _ stored)).
 pose(history:=and_right _ _ _(and_left _ _ _(and_left _ _ _ layout))).
 pose(cert:=CutAppBase.tip _ true _ _ _ _ _ (and_left _ _ _ geo)history).
 pose(eq:=and_left _ _ _(and_right _ _ _(and_right _ _ _ geo))).
 pose(operand:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)eq source).
 pose(bounds:=CutCodomain.label_fields _ _ _ _ _ _ _ _ operand).
 pose(off:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ bill)))).
 pose(small_t:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 subject)off).
 pose(small_B:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 family)off).
 assert(limits:forall i,i<5->le G(nth i[e 12;e 13;a 2;a 3;a 5]Zero)(e 7)).
 { intros [|[|[|[|[|i]]]]] idx;try lia;cbn[nth].
   3:exact(CutAppBase.field G e a 2 ltac:(lia)cert).
   3:exact(CutAppBase.field G e a 3 ltac:(lia)cert).
   all:eapply transitive;[|exact width];first[exact(fst(fst bounds))|exact(snd(fst bounds))|exact crossed]. }
 pose(cap:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ fund))))).
 pose(fitsQ:=transitive _ _ _ _ bound cap).
 pose(v:=CutRequests.fields(e 9)(e 10)h out(Borrow.tape e a)p base k).
 assert(req:derives G(CutState.ready Frame.rel false e v(Add k h))).
 { exact(CutRequests.assembled _ _ false _ _ _ _ _ _ _ _ _ _ frame source ht stored(reflexive _ _)bound). }
 assert(tapeFits:le G(Borrow.tape e a)(e 5)).
 { pose(borrow:=fun i=>nth i[e 12;e 13;a 2;a 3;a 5]Zero).
   pose(w:=CutSpine.word e);pose(word:=CutAppDescent.tip_paid G e borrow limits).
   pose(args:=fun i=>match i with 0=>w|_=>CutSpine.tip borrow end).
   assert(fit:Workspace.small G args w)by(intros [|i];[apply reflexive|exact word]).
   pose(fee:=Workspace.pay G(ArithmeticTableAppend.append Zero(Succ(Var 0))Zero(Var 1))args w ltac:(vm_compute;lia)fit).
   eapply transitive;[exact fee|];eapply transitive;[|exact rawfloor].
   apply(ArithmeticTermTowerBounds.height_monotone 512 1024 ltac:(lia)). }
 assert(labelFits:le G out(e 5)).
 { pose(args:=fun i=>nth i[a 2;a 3;u;A]Zero).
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
 exact(Walk.run G K X e v(Add k h)small observe extra
 (and_intro _ _ _ geo(and_intro _ _ _ fees(Inputs.put _ _ _ _ roots)))setup fit req).
Qed.
Print Assumptions run.
