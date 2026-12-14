(** Install the signed application on the two original equation children. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedAppEquality Require Left.
From ManuscriptFundedImages Require Actual.
From ManuscriptFundedApplication Require Replay.
From ManuscriptFundedStructural Require Stage Ports.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFormationGraph Require CutFrames CutPlan CutBranches CutSpine CutAppChildren CutClause RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticTypedSourceApplicationRules
 ArithmeticSourceJudgmentFields ArithmeticCallSyntax ArithmeticClauseInvariant ArithmeticNaturalFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.application_eq.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Definition fresh(w:env) m A B f f' u u':env:=fun i=>nth i[w 2;w 3;m;Zero;A;B;f;f';u;u';w 17]Zero.
Section Site.
Context {G mode e v s a ps n g tape w m}(D:Stage.data G node mode e v s a ps n g tape w m).
Theorem write h m' A B f u f' u' (pred:derives G(Eq(Succ h)s))
 (lhs:Replay.selected G mode e(Left.regs w a)(Left.application a)(Left.label w)m' A B f u)
 (rhs:derives G(Eq(w 18)(ap f' u')))(op:derives G(image mode e w(a 7)f'))(arg:derives G(image mode e w(a 9)u')):
 CutPlan.plan G Frame.rel mode e v s node a ps.
Proof.
 destruct lhs as [nd ct name limits fields frow product urow domain].
 pose(vis:=Left.visible D).
 pose(view:=ArithmeticTypedSourceApplicationRules.tj_fields G(w 2)(w 3)(ap f u)(w 17)(w 2)(w 3)(w 16)(w 17)name).
 pose(nat:=Left.at_depth D).
 set(new:=fresh w m' A B f f' u u').
 pose(old:=Stage.guard D);Left.guard_fields old;Left.guard_fields fields.
 assert(number:derives G(fact(e 6)(Succ(e 5))Natural[w 2;m']))by Left.part fields.
 pose(at_image:=fun t y sc (im:derives G(image mode e w t y))=>Actual.from_row G mode e w tape(v 6)n g(a 2)m' t y
   (Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.roots D)(Stage.history D)nat number sc im).
 assert(fn:derives G(fact(e 2)(Succ(e 1))Scope[a 2;a 7]))by Left.part old.
 assert(un:derives G(fact(e 2)(Succ(e 1))Scope[a 2;a 9]))by Left.part old.
 pose(fp:=at_image _ _ fn op);pose(up:=at_image _ _ un arg).
 assert(fit:Workspace.small G new(e 7)).
 { intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];unfold new,fresh;cbn[nth];
   first[exact(limits 0)|exact(limits 1)|exact(limits 2)|apply zero|exact(limits 4)|exact(limits 5)|
         exact(limits 6)|exact(and_left _ _ _ fp)|exact(limits 7)|exact(and_left _ _ _ up)|exact(limits 8)|destruct i;apply zero]. }
 refine(CutPlan.Replay G Frame.rel mode e v s node a ps new h pred _ fit _ (eq_reflexivity _ _) _).
 - eapply ArithmeticEquality.transitivity;[|exact(ArithmeticEquality.symmetry _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _ vis))))].
   apply ArithmeticTypedSourceApplicationRules.ej_equal;first[apply eq_reflexivity|exact(fst(snd(snd view)))|exact(ArithmeticEquality.symmetry _ _ _ rhs)].
 - unfold RuleGraph.guard;cbn[RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application_equality
   make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
   rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn[map subst_term new fresh nth].
   repeat first[Left.part fields|exact(and_right _ _ _ fp)|exact(and_right _ _ _ up)|apply and_intro].
 - intros i j idx.
   pose(available:=CutAppChildren.goal_budget G e node new fit (Stage.price D)i j idx).
   pose(port:=@ManuscriptFundedStructural.Ports.equality G mode e v s (CutPlan.at_slot ps i) w tape (a 0)(a 1)m
    (Stage.ready D)(Stage.setup D)(Stage.same D)(Stage.less D)(Stage.history D)
    (fun z hz=>Stage.fields D z ltac:(lia))(Stage.tape_paid D _ nat)(Stage.num D)(Stage.context_row D)nd ct).
   destruct i as [|[|i]];[| |destruct i;discriminate];inversion idx;subst j.
   + exact(port _ _ _ _ _ _ (fst(Stage.children D 0 ltac:(cbn;lia)))available frow op product).
   + exact(port _ _ _ _ _ _ (fst(Stage.children D 1 ltac:(cbn;lia)))available urow arg domain).
Qed.
End Site.
Print Assumptions write.
