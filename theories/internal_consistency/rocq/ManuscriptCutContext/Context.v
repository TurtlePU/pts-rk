(** The weakening tape starts at the actual destination of a cut prefix.
    One independent elementary allowance covers all cells in each tape. *)
From Stdlib Require Import List Lia.
From ManuscriptCutContext Require Price State Step Path.
From ManuscriptCompactPrice Require Budget.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase CutAppTips CutAppDescent CutBranches CutCollect CutCodomain.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticCallArguments ArithmeticPairDeductions
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticTermTowerBounds ArithmeticCallBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Definition borrowed W U:=Add(it 336 W)U.
Definition base(mode:bool)(e:env):=if mode then Price.source(e 1) else borrowed(e 1)(e 19).
Definition fee W U:=it 80(borrowed W U).
Lemma first_phase G W D (fit:le G D W):le G(Budget.price(Price.source W)D)(it 336 W).
Proof.
 eapply transitive;[apply Budget.limit;eapply transitive;[exact fit|apply ArithmeticTermTowerBounds.increasing]|].
 exact(Budget.fixed_height G(Price.source W)).
Qed.
Section Frames.
Context G (e:env)(geom:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e)).
Let W:=e 1.
Let cap:=e 7.
Let width:le G W cap:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geom)))).
Let root:=and_left _ _ _ geom.
Let incoming:=and_left _ _ _(and_right _ _ _(and_right _ _ _ setup)).
Let eq:=and_left _ _ _(and_right _ _ _(and_right _ _ _ geom)).
Let arg:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)eq incoming.
Let bounds:=CutCodomain.label_fields _ _ _ _ _ _ _ _ arg.
Let avail:=and_left _ _ _ setup.
Lemma bank mode:derives G(Step.bank mode e(base mode e)).
Proof.
 apply and_intro;[exact(and_left _ _ _ avail)|]. apply and_intro;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ avail)))|].
 destruct mode;[apply reflexive|apply ArithmeticDigitBounds.extend_left].
Qed.
Lemma start:derives G(State.account W(base true e)(CutAppBase.base e)).
Proof.
 apply and_intro.
 - eapply transitive;[exact(snd(fst bounds))|]. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|apply Price.base].
 - eapply transitive;[|apply Price.base]. eapply transitive;[|exact(Workspace.field _ _ _ _ _ 1 arg)].
   cbn[nth];unfold tj,unary;do 2(eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]);
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
    apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.
Lemma cut T len v(trace:derives G(CutSpine.path true e T(CutSpine.cut_base e)len(CutSpine.tip v))):
 derives G(State.account W(base true e)v).
Proof. exact(Path.from_path G true e _ T len(CutAppBase.base e)v(bank true)(Path.root_price G e(CutAppBase.base e)root width)start trace). Qed.
Theorem from_frame mode w T seed(trace:derives G(CutFrames.traces mode e w T seed)):
 derives G(State.account W(base mode e)w).
Proof.
 destruct mode;[exact(cut _ _ _ (and_right _ _ _ trace))|].
 pose(r:=and_right _ _ _ trace);pose(h:=and_right _ _ _ r);pose(pre:=CutAppTips.prefix w);pose(v:=CutAppTips.borrowed e w).
 pose(trace0:=and_left _ _ _ h);pose(seen:=cut _ _ pre trace0).
 pose(cert:=CutAppBase.tip _ true _ _ _ _ _ root trace0).
 assert(bounds0:le G(w 11)(it 336 W)).
 { exact(transitive _ _ _ _(and_left _ _ _ seen)(first_phase G W(w 9)(CutAppBase.field G e pre 1 ltac:(lia)cert))). }
 assert(account:derives G(State.account W(base false e)v)).
 { apply and_intro.
   - eapply transitive;[exact bounds0|]. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply Price.base].
   - exact(transitive _ _ _ _(and_left _ _ _ r)(Price.base G W(e 13))). }
 assert(seedfits:le G(CutSpine.tip v)(CutSpine.word e)).
 { apply CutAppDescent.tip_paid;intros [|[|[|[|[|i]]]]] idx;try lia.
   3:exact(CutAppBase.field G e pre 2 ltac:(lia)cert).
   3:exact(CutAppBase.field G e pre 3 ltac:(lia)cert).
   all:eapply transitive;[|exact width];first[exact(fst(fst bounds))|exact(snd(fst bounds))|exact(and_left _ _ _ r)]. }
 exact(Path.from_path G false e _ T(w 5)v w(bank false)seedfits account(and_right _ _ _ h)).
Qed.
Theorem from_image mode w T seed A Y
 (trace:derives G(CutFrames.traces mode e w T seed))(fit:le G(ext(w 1)A)W)
 (image:derives G(CutSpine.act_term mode e(w 5)(w 4)A Y)):
 le G(ext(w 3)Y)(fee W(e 19)).
Proof.
 pose(prev:=from_frame mode w T seed trace).
 pose(next:=Step.extension G mode e(base mode e)(w 1)(w 3)(w 5)(w 4)A Y(bank mode)fit(and_left _ _ _ prev)(and_right _ _ _ prev)image).
 destruct mode.
 - eapply transitive;[exact next|]. eapply transitive;[exact(first_phase G W _ fit)|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTermTowerBounds.increasing].
 - eapply transitive;[exact next|]. eapply transitive;[apply Budget.limit|apply Budget.fixed_height].
   eapply transitive;[exact fit|]. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 336)|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Theorem from_child mode w T seed c dn A x B Y
 (trace:derives G(CutFrames.traces mode e w T seed))
 (child:derives G(fact(e 2)(Succ W)Tree[c;tj dn(ext(w 1)A)x B]))
 (image:derives G(CutSpine.act_term mode e(w 5)(w 4)A Y))(room:le G(fee W(e 19))cap):
 le G(ext(w 3)Y)cap.
Proof.
 exact(transitive _ _ _ _(from_image mode w T seed A Y trace(snd(fst(CutCodomain.label_fields _ _ _ _ _ _ _ _ child)))image)room).
Qed.
End Frames.
Print Assumptions from_frame.
Print Assumptions from_child.
