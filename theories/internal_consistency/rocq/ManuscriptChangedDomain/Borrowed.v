(** Recover the zero-cutoff weakness request from the actual retained digit.
    Its old key is the physical equality key, independent of the frame donor. *)
From Stdlib Require Import List Lia.
From ManuscriptChangedDomain Require WeakEdge.
From ManuscriptFormationGraph Require CutFrames CutCodomain CutSpine CutBinder CutAppBase CutCollect CutAppDescent CutState.
From ManuscriptFormationHeight Require Original.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Borrow Original.
From ManuscriptFundedSource Require Fees Bill.
From ManuscriptFundedApplication Require Payment.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rr e q xs:=(fact(e 6)(Succ(e 5))q xs).
Local Abbreviation act0 e a x y:=(CutSpine.act_term false e Zero(a 5)x y).
Definition start e a T:=CutBinder.live e T(a 5)a(fun _=>Zero).
Theorem weak G e a T j y seed n g m d X X' S Y Y' S' c k
 (w:=start e a T)(E:=cj(a 2)(a 3))(out:=ej(a 2)(a 3)Y Y' S')
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (fees:derives G(Fees.conditions e))(roots:derives G(Original.data e n g))
 (layout:derives G(Frame.layout true e a T j y seed))(crossed:le G(a 5)(e 1))
 (num:derives G(rr e Natural[a 2;m]))(ctx:derives G(rr e Context[m;a 3]))
 (src:derives G(fact(e 2)(Succ(e 1))Tree[d;ej(e 12)(e 13)X X' S]))
 (sx:derives G(act0 e a X Y))(sx':derives G(act0 e a X' Y'))(ss:derives G(act0 e a S S'))
 (label_size:le G out(e 0))(stored:derives G(CutState.stored e E c k))(cap:le G(Add k d)(e 8)):
 derives G(CutState.answer e out(Add k d)).
Proof.
 pose(fund:=and_left _ _ _ setup);pose(raw:=and_left _ _ _(and_right _ _ _ setup)).
 pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))).
 pose(dst:=and_left _ _ _(and_right _ _ _(and_right _ _ _ fund))).
 pose(width:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G _ _ wb)dst).
 pose(dim:=and_left _ _ _(and_right _ _ _ fund)).
 pose(depth:=ManuscriptFormationHeight.Original.from_tree _ _ _ _ _ _ _ raw dim
  (transitive _ _ _ _ width(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 5))
  (and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ fund))))))src).
 pose(history:=and_right _ _ _(and_left _ _ _(and_left _ _ _ layout))).
 pose(cert:=CutAppBase.tip _ true _ _ _ _ _ (and_left _ _ _ geo)history).
 pose(root:=and_left _ _ _ geo).
 pose(b:=Bill.paid _ _ geo fees);pose(troom:=and_left _ _ _ b).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 261 G(e 7))troom).
 pose(wq:=transitive _ _ _ _ wb bq).
 pose(old:=and_left _ _ _(and_right _ _ _(and_right _ _ _ setup))).
 pose(eq:=and_left _ _ _(and_right _ _ _(and_right _ _ _ geo))).
 pose(operand:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq old).
 pose(labels:=CutCodomain.label_fields _ _ _ _ _ _ _ _ operand).
 pose(base:=fun i=>nth i[e 12;e 13;a 2;a 3;a 5]Zero).
 assert(bounds:Workspace.small G base(e 7)).
 { intros [|[|[|[|[|i]]]]];unfold base;cbn[nth];first[exact(CutAppBase.field G e a 2 ltac:(lia)cert)|
   exact(CutAppBase.field G e a 3 ltac:(lia)cert)|exact(transitive _ _ _ _ (fst(fst labels))wb)|
   exact(transitive _ _ _ _ (snd(fst labels))wb)|exact(transitive _ _ _ _ crossed wb)|destruct i;apply zero]. }
 pose(word:=CutAppDescent.tip_paid G e base(fun i _=>bounds i)).
 assert(trace:derives G(CutFrames.traces false e w(Borrow.tape e a)E)).
 { exact(and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _ crossed(and_intro _ _ _ history(CutSpine.begin_path _ false _ _ word)))). }
 pose(tape:=Payment.tape _ true _ _ _ _ (and_left _ _ _(and_left _ _ _ layout))crossed wb troom).
 assert(fit:forall i,i<13->le G(w i)(e 0)).
 { intros i idx;do 13(destruct i as [|i];[unfold w,start,CutBinder.live;cbn[nth];first[apply zero|exact tape|
   exact(transitive _ _ _ _ crossed wq)|exact(transitive _ _ _ _ (fst(fst labels))wq)|
   exact(transitive _ _ _ _ (snd(fst labels))wq)|
   lazymatch goal with |-derives _ (Le (a ?n) _)=>eapply transitive;[exact(CutAppBase.field G e a n ltac:(lia)cert)|first[exact wq|exact bq]]end]|]);lia. }
 exact(WeakEdge.run G e w(Borrow.tape e a)E n g d d X X' S Y Y' S' c k m geo setup fees roots trace(zero _ _)fit
   num ctx src depth sx sx' ss label_size stored cap).
Qed.
Print Assumptions weak.
