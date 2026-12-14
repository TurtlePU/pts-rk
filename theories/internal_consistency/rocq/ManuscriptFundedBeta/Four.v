From ManuscriptCutScope Require Board.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.

(** Issue the four actual child sites. The family and body reuse one new
    tape, with the same lifted operand, decoded numeral and raw context. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppGuards CutAppDescent CutAppBase CutAppTips CutBranches CutPlan CutCodomain CutAppChildren CutAppHidden.
From ManuscriptFundedApplication Require Ports Payment.
From ManuscriptCutContext Require Context.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedBeta Require Site.
From PTSrk.SelfConsistency Require Import ArithmeticContextConstructors ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation node:=RuleGraph.beta.
Definition timeline (inner outer:term)(i:nat):=match i with 1|2=>inner|_=>outer end.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Theorem issue G mode(e v w a:env) ps tape m dm A B s u l
 (new:=Site.fresh a w m dm A B s u)
 (under:=CutAppDescent.below w(a 3)dm l(a 4)A)
 (next:=CutAppDescent.next_tape e w tape(a 3)dm l(a 4)A)
 (site:Site.picked G mode e w a m dm A B s u l)
 (geo:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (old:derives G(RuleGraph.guard(e 1)(e 2)node a))
 (ns:derives G(Eq(a 0)(w 0)))(cs:derives G(Eq(a 1)(w 1)))
 (trace:derives G(CutFrames.traces mode e w tape(v 6)))
 (fields:forall i,i<13->le G(w i)(e 0))
 (small:Workspace.small G new(e 7))
 (bound:le G(Succ(w 5))(e 1))(tapes:le G(it 261(e 7))(e 0))
 (contexts:le G(Context.fee(e 1)(e 19))(e 7))(big:le G(it 256(e 7))(e 5))
 (rows:CutPlan.source_children G e v ps(RuleGraph.kids node a))
 (num:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))(sn:derives G(row e Natural[dm;Succ m])):
 forall i j,nth_error(RuleGraph.kids node new)i=Some j->
 Ports.issued G mode e v (timeline next tape i)(CutPlan.at_slot ps i)(CutPlan.at_slot(RuleGraph.kids node a)i)j.
Proof.
 destruct site as [guard shape raise dom fam body arg low high prices].
 pose(sc:=fst(CutAppHidden.scopes G true(e 5)(e 6)new guard)).
 assert(wb:le G(e 1)(e 7))by pull geo.
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))big).
 pose(wq:=transitive _ _ _ _ wb bq).
 pose(fee:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 261 ltac:(lia) G(e 7))tapes).
 pose(b0:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))fee).
 pose(w0:=transitive _ _ _ _ wb b0).
 pose(src:=and_left _ _ _(and_right _ _ _ setup));pose(dst:=and_left _ _ _(and_left _ _ _ setup)).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G(e 1)(e 5)(e 2)(e 6)op xs wq src dst).
 pose(physical:=fst(rows 1 ltac:(cbn;lia))).
 pose(cast:=ArithmeticBinaryConstructors.binary_equal G GExtend _ (a 4) _ (a 4) cs(eq_reflexivity _ _)).
 pose(tree:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _) (ArithmeticTypedSourceApplicationRules.tj_equal _ _ _ _ _ _ _ _ _
 (eq_reflexivity _ _)cast(eq_reflexivity _ _)(eq_reflexivity _ _))physical).
 pose(cfit:=Context.from_child G e geo setup mode w tape(v 6) _ _ _ _ _ A trace tree dom contexts).
 destruct(Site.grades G(e 1)(e 2)a old)as [_ older].
 pose(onum:=two_equal _ _ _ _ _ _ _ _ ns(eq_reflexivity _ _)(copy _ _ (Board.original_number G true a _ _ old))).
 pose(nb:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 (Board.original_number G true a _ _ old))wb).
 pose(spine:=CutAppDescent.descend G mode e w tape(v 6)(a 2)m(a 3)dm l(a 4)A _ _ _ geo setup trace tree onum num(copy _ _ older)sn dom raise nb(small 2)(small 3)cfit(prices 6 ltac:(lia))).
 pose(paid:=Payment.tape _ mode e w tape(v 6)trace(ArithmeticCallBounds.forget_successor _ _ _ bound)wb tapes).
 pose(nextpaid:=Payment.tape _ mode e under next(v 6)spine bound wb tapes).
 pose(cert:=CutAppTips.certified _ mode e under next(v 6)geo setup spine).
 assert(fit:forall i,i<13->le G(under i)(e 0)).
 { intros [|[|[|[|[|[|i]]]]]] h;try(apply fields;lia).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 0 ltac:(lia)cert) w0).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 1 ltac:(lia)cert) w0).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 2 ltac:(lia)cert) b0).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 3 ltac:(lia)cert) b0).
   exact(transitive _ _ _ _ (CutAppBase.field _ _ under 4 ltac:(lia)cert) b0).
   exact(transitive _ _ _ _ bound w0). }
 assert(cquery:le G(invoke Context[Succ m;ext(w 3)A])(e 5)).
 { set(q:=fun i=>nth i[m;ext(w 3)A]Zero).
   assert(receipt:Workspace.small G q(e 7)).
   { intros [|[|i]];unfold q;cbn[nth];first[exact(small 2)|exact cfit|destruct i;apply zero]. }
   pose proof(Workspace.pay _ (invoke Context[Succ(Var 0);Var 1])q _ ltac:(vm_compute;lia) receipt)as d.
   rewrite ArithmeticCallSyntax.invoke_subst in d;exact(transitive _ _ _ _ d big). }
 pose(inner:=ArithmeticContextConstructors.extension G(e 5)(e 6)m(w 3)A dst ctx sc cquery).
 intros i j idx;pose(p:=CutAppChildren.goal_budget G e node new small fee i j idx).
 destruct i as [|[|[|[|i]]]];[| | | |destruct i;discriminate];inversion idx;subst j.
 all:match goal with |- Ports.issued _ _ _ _ _ (CutPlan.at_slot _ ?i) _ _=>destruct(rows i ltac:(cbn;lia))as [sr de]end.
 - exact(Ports.child G mode e v w tape m _ _ _ _ _ _ _ ns cs w0 trace fields paid num ctx sr de p dom low).
 - exact(Ports.child G mode e v under next(Succ m) _ _ _ _ _ _ _ (eq_reflexivity _ _)cast w0 spine fit nextpaid sn inner sr de p fam high).
 - exact(Ports.child G mode e v under next(Succ m) _ _ _ _ _ _ _ (eq_reflexivity _ _)cast w0 spine fit nextpaid sn inner sr de p body fam).
 - exact(Ports.child G mode e v w tape m _ _ _ _ _ _ _ ns cs w0 trace fields paid num ctx sr de p arg dom).
Qed.
Print Assumptions issue.
