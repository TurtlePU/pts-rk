(** The operator child pays the original product query. Inverting its actual
    offset image synchronizes the operator port and the application guard. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftNodeView ArithmeticBinaryConstructors
 ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticScopeConstructors ArithmeticScopeCarrier
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticCallArguments ArithmeticTermTowerBounds.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppChildren CutAppBase CutAppHidden CutPlan RuleGraph.
From ManuscriptCutOffset Require Bank Actions Guard.
From ManuscriptCutScope Require Board.
From ManuscriptFundedApplication Require Ports Replay Cut Images.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation rn:=rename_term.
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation edge e k d:=(CutSpine.act_term false e k d).
Local Abbreviation tag:=RuleGraph.application.
Lemma product_bound G e v ps a (kids:CutPlan.source_children G e v ps(RuleGraph.kids tag a)):
 derives G(Le(pi(a 4)(a 5))(e 1)).
Proof. exact(snd(CutAppChildren.label_bound _ _ _ _ _ _ (Workspace.field _ _ _ _ _ 1(fst(kids 0 ltac:(cbn;lia)))))). Qed.
Lemma product_scope G (e a v:env) (fit:derives G(Le(pi(a 4)(a 5))(e 1)))
 (old:derives G(RuleGraph.guard(e 1)(e 2)tag a))(raw:derives G(model(e 1)(e 2)(Succ(e 1))))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v))):
 derives G(fact(v 0)(Succ(Bank.source(e 1)))Scope[a 2;pi(a 4)(a 5)]).
Proof.
 pose(C:=Bank.source(e 1));pose(md:=ArithmeticOffsetSubstitutionSetup.source_model _ _ bank).
 pose(copy:=fun n x=>ArithmeticScopeCarrier.lift_fact G(e 1)C(e 2)(v 0) Scope[n;x](reflexive _ _)raw md).
 destruct(CutAppHidden.scopes G false _ _ a old)as [dom fam].
 exact(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.PiNode _ _ _ _ _ md(copy _ _ dom)(copy _ _ fam)
 (ArithmeticScopeCarrier.field_limit G(e 1)(a 2)_(Workspace.field _ _ _ _ _ 1(Board.original_number G false a _ _ old))fit)).
Qed.
Theorem split G e k d A B y Z (table:derives G(Actions.physical e))(im:derives G(edge e k d(pi A B)y))
 (use:forall J f C K,mv G J f->
 derives J(edge(act f e)(rn f k)(rn f d)(rn f A)C)->
 derives J(edge(act f e)(Succ(rn f k))(rn f d)(rn f B)K)->
 derives J(edge(act f e)(rn f k)(rn f d)(pi(rn f A)(rn f B))(pi C K))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticOffsetShiftNodeView.node_view _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ _ _ _ _ table im)].
 match goal with |-derives (?T::?K) _=>pose(r:=here K T);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(e 19)T)end.
 eapply(use _ _ (Var 1)(Var 0)m);[exact(and_left _ _ _(and_right _ _ _ r))|exact(and_right _ _ _(and_right _ _ _ r))|].
 pose proof(m _ im)as out;unfold CutSpine.act_term,ArithmeticOffsetShiftProgram.fact in out;
 rewrite fact_rename in out;cbn [map] in out;rewrite ArithmeticBinaryConstructors.binary_rename in out.
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(and_left _ _ _ r)|exact out].
Qed.
Theorem select G (e v w a:env) Y A B f u
 (raw:derives G(model(e 1)(e 2)(Succ(e 1))))(old:derives G(RuleGraph.guard(e 1)(e 2)tag a))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v)))(table:derives G(Actions.physical e))
 (k:derives G(Le(w 5)(a 2)))(cap:derives G(Le(w 4)(e 1)))
 (cost:derives G(Le(ArithmeticTermTowerBounds.iterate 2(e 1))(e 7)))(images:derives G(Le(e 19)(e 7)))
 (tip:derives G(CutSpine.certified e(CutSpine.tip w)))
 (num:derives G(row e Natural[w 2;Add(a 2)(w 4)]))(ctx:derives G(row e Context[Add(a 2)(w 4);w 3]))
 (dep:derives G(Eq(a 0)(w 0)))(cx:derives G(Eq(a 1)(w 1)))
 (label:derives G(Eq(tj(w 2)(w 3)(binary TApp f u)(w 17))Y))
 (fn:derives G(edge e(w 5)(w 4)(a 6)f))(arg:derives G(edge e(w 5)(w 4)(a 7)u))
 (res:derives G(edge e(w 5)(w 4)(a 8)(w 17)))
 (dom:derives G(edge e(w 5)(w 4)(a 4)A))(fam:derives G(edge e(Succ(w 5))(w 4)(a 5)B))
 (prod:derives G(edge e(w 5)(w 4)(pi(a 4)(a 5))(pi A B))):
 Replay.selected G false e w a Y(Add(a 2)(w 4))A B f u.
Proof.
 pose(bound:=fun k x y (im:derives G(edge e k(w 4)x y))=>transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 im)images).
 refine(Replay.Build_selected _ _ _ _ _ _ _ _ _ _ _ dep cx label _ _ fn prod arg dom).
 - apply Cut.fit;[exact(CutAppBase.field _ _ _ 2 ltac:(lia)tip)|exact(CutAppBase.field _ _ _ 3 ltac:(lia)tip)|
 exact(transitive _ _ _ _(ArithmeticTermTowerBounds.sum_bound G(a 2)(w 4)(e 1)(Workspace.field _ _ _ _ _ 1(Board.original_number G false a _ _ old))cap)cost)|
 exact(bound _ _ _ dom)|exact(bound _ _ _ fam)|exact(bound _ _ _ fn)|exact(bound _ _ _ arg)|exact(bound _ _ _ res)].
 - exact(Guard.weak G false e a v(w 5)(w 4)(w 2)(w 3)Zero A B f u(w 17)Zero old raw bank table k cap
 dom fam fn arg res(eq_reflexivity _ _)num ctx(eq_reflexivity _ _)).
Qed.
Print Assumptions select.
