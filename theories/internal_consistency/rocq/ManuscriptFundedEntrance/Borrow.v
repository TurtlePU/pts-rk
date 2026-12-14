(** The weakened donor starts in the selected cut digit's destination
    context. Its two offset rows name the subject and classifier directly. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutCodomain CutSpine CutBinder CutBranches CutCollect CutAppBase CutAppDescent.
From ManuscriptFundedFrame Require Frame.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticCallBounds ArithmeticContextInsertionSyntax
 ArithmeticTypedVariable ArithmeticTermTowerBounds ArithmeticCallArguments.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation offset e k m t u:=(ArithmeticOffsetShiftProgram.fact(e 20)(Succ(e 19))k m t u).
Definition values(e:env)u A:env:=fun i=>nth i[e 16;e 14;Zero;u;A;Zero]Zero.
Definition tape(e a:env):=CutBinder.fresh_tape e(CutBinder.donor_base e a(a 5)).
Definition live(e a:env)u A:=RoundLogic.call(Frame.opened false)
 [tape e a;e 10;tj(a 2)(a 3)u A;cj(a 2)(a 3)]e.

Theorem from_cut G e a T j out seed u A
 (geometry:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (selected:derives G(Frame.layout true e a T j out seed))
 (crossed:le G(a 5)(e 1))(tape_room:le G(it 261(e 7))(e 0))(offset_room:le G(e 19)(e 0))
 (subject:derives G(offset e Zero(a 5)(e 16)u))(classifier:derives G(offset e Zero(a 5)(e 14)A)):
 derives G(live e a u A).
Proof.
 pose(trace:=and_left _ _ _(and_left _ _ _ selected)).
 pose(history:=and_right _ _ _ trace).
 pose(valid:=and_right _ _ _ selected).
 pose(geom:=and_right _ _ _ geometry).
 pose(eq:=and_left _ _ _(and_right _ _ _ geom));pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geom)))).
 pose(operand:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)eq(and_left _ _ _(and_right _ _ _(and_right _ _ _ setup)))).
 pose(bounds:=CutCodomain.label_fields _ _ _ _ _ _ _ _ operand).
 pose(cert:=CutAppBase.tip _ true _ _ _ _ _ (and_left _ _ _ geometry)history).
 pose(w:=CutBinder.live e T(a 5)a(values e u A)).
 pose(borrowed:=fun i=>nth i[e 12;e 13;a 2;a 3;a 5]Zero).
 assert(word:le G(CutBinder.donor_base e a(a 5))(CutSpine.word e)).
 { apply(CutAppDescent.tip_paid G e borrowed);intros [|[|[|[|[|i]]]]] idx;try lia.
   3:exact(CutAppBase.field G e a 2 ltac:(lia)cert).
   3:exact(CutAppBase.field G e a 3 ltac:(lia)cert).
   all:eapply transitive;[|exact wb];first[exact(fst(fst bounds))|exact(snd(fst bounds))|exact crossed]. }
 assert(pay:le G T(e 0)).
 { eapply(CutBinder.tape_room G true e T _ _ _ (e 1)(e 0)history crossed).
   pose(v:=fun i=>match i with 0=>CutSpine.word e|_=>e 1 end).
   assert(fit:forall i,le G(v i)(CutSpine.word e))by(intros [|i];[apply reflexive|exact(transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G(e 7)))]).
   exact(transitive _ _ _ _(ArithmeticTermTowerBounds.expression_bound(RoundPath.tape_limit(Var 0)(Var 1))G v _ fit)tape_room). }
 pose(bq:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 261 G(e 7))tape_room).
 pose(wq:=transitive _ _ _ _ wb bq).
 assert(small:forall i,i<5->le G(a i)(e 0)).
 { intros [|[|[|[|[|i]]]]] idx;try lia.
   1,2:eapply transitive;[|exact wq].
   3,4,5:eapply transitive;[|exact bq].
   all:lazymatch goal with |-derives _ (Le (?r ?n) _)=>exact(CutAppBase.field G e r n ltac:(lia)cert)end. }
 pose(field:=fun k m s x i (row:derives G(offset e k m s x))=>transitive _ _ _ _(Workspace.field _ _ _ _ _ i row)offset_room).
 unfold live;rewrite Frame.opened_at.
 eapply(RoundLogic.introduce G 19 _ _ _ _ w).
 - intros i h;do 19(destruct i as [|i];[unfold w,CutBinder.live,values;cbn[nth];first[apply zero|exact pay|exact(transitive _ _ _ _ crossed wq)|
   exact(transitive _ _ _ _(fst(fst bounds))wq)|exact(transitive _ _ _ _(snd(fst bounds))wq)|
   exact(field _ _ _ _ 2 subject)|exact(field _ _ _ _ 2 classifier)|exact(field _ _ _ _ 3 subject)|exact(field _ _ _ _ 3 classifier)|
   lazymatch goal with |-derives _ (Le (a ?n) _)=>apply(small n);lia end]|]);lia.
 - rewrite Frame.packet;apply and_intro;[apply and_intro|exact valid].
   + exact(and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _ crossed(and_intro _ _ _ history(CutSpine.begin_path _ false _ _ word)))).
   + apply or_right,or_left;repeat first[exact eq|exact subject|exact classifier|apply eq_reflexivity|apply and_intro].
Qed.
Print Assumptions from_cut.
