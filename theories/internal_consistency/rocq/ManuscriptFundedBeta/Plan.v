(** Write the selected equality judgment using its four physical children
    at the preceding proof height. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedBeta Require Four Site.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedApplication Require Issued Ports.
From ManuscriptCutScope Require Board.
From ManuscriptCutContext Require Context.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppView CutAppGuards CutAppBase CutAppTips CutBranches CutPlan CutState CutAppDescent.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation node:=RuleGraph.beta.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Theorem run G mode(e v:env)s(w a:env) ps tape m dm A B t u l j
 (ready:derives G(CutState.ready Frame.rel mode e v s))(setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (same:derives G(Eq(e 5)(e 0)))(old:derives G(RuleGraph.guard(e 1)(e 2)node a))
 (layout:derives G(CutFrames.layout mode e w tape(RuleGraph.label node a)(v 3)(v 6)))
 (fields:forall i,i<13->le G(w i)(e 0))
 (num:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))(sn:derives G(row e Natural[dm;Succ m]))
 (dmfit:le G dm(e 7))(mfit:le G m(e 7))(crossings:le G(Succ(w 5))(e 1))
 (tapes:le G(it 261(e 7))(e 0))(contexts:le G(Context.fee(e 1)(e 19))(e 7))(big:le G(it 256(e 7))(e 5))
 (rows:CutPlan.source_children G e v ps(RuleGraph.kids node a))(pred:derives G(Eq(Succ j)s))
 (picked:Site.picked G mode e w a m dm A B t u l):CutPlan.plan G Frame.rel mode e v s node a ps.
Proof.
 pose(trace:=and_left _ _ _ layout);pose(actions:=CutAppView.read _ true mode e w a(v 3)(and_right _ _ _ layout)).
 pose(d:=and_left _ _ _ actions);pose(D:=and_left _ _ _(and_right _ _ _ actions)).
 pose(name:=and_left _ _ _(and_right _ _ _(and_right _ _ _ actions))).
 pose(new:=Site.fresh a w m dm A B t u).
 pose(site:=picked);destruct site as [gd shape _ _ _ _ _ _ _ price].
 assert(target:derives G(Eq(RuleGraph.label node new)(v 3))).
 { eapply ArithmeticEquality.transitivity;[|exact(ArithmeticEquality.symmetry _ _ _ name)].
   apply ArithmeticTypedSourceApplicationRules.ej_equal;first[exact(ArithmeticEquality.symmetry _ _ _ shape)|apply eq_reflexivity]. }
 pose(tip:=CutAppTips.certified _ mode e w tape(v 6)geo setup trace).
 assert(wb:le G(e 1)(e 7))by pull geo.
 pose(bound:=fun op xs i (f:derives G(fact(e 2)(Succ(e 1))op xs))=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i f)wb).
 destruct(Site.grades G(e 1)(e 2)a old)as [[lo hi] _].
 assert(small:Workspace.small G new(e 7)).
 { intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];unfold new,Site.fresh,CutAppGuards.fresh;cbn[nth].
   all:first[exact(CutAppBase.field _ _ w 2 ltac:(lia)tip)|exact(CutAppBase.field _ _ w 3 ltac:(lia)tip)|exact mfit|exact dmfit|
   exact(price 0 ltac:(lia))|exact(price 1 ltac:(lia))|exact(price 2 ltac:(lia))|exact(price 3 ltac:(lia))|
   exact(price 4 ltac:(lia))|exact(price 5 ltac:(lia))|exact(bound _ _ 0 lo)|exact(bound _ _ 0 hi)|
   exact(bound _ _ 1 lo)|exact(bound _ _ 1 hi)|destruct i;apply zero]. }
 pose(b0:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 261 G(e 7))tapes).
 refine(CutPlan.Replay _ _ _ _ _ _ _ _ _ new j pred target small gd (eq_reflexivity _ _) _).
 intros i x idx;pose(r:=Four.issue _ mode e v w a ps tape m dm A B t u l picked geo setup old d D trace fields small crossings tapes contexts big rows num ctx sn i x idx).
 exact(Issued.port _ mode e v s _ _ _ _ ready setup same(transitive _ _ _ _ wb b0)r).
Qed.
Print Assumptions run.
