(** Install the three visible application images alongside the hidden
    product at its compact width. The classifier scope is derived by
    following the substitution stored in the original rule. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax
 ArithmeticSubstitutionScope ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticTermTowerBounds
 ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticDigitBounds ArithmeticModelCarrier.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppGuards CutAppBase CutAppTips.
From ManuscriptCutScope Require Board Rows.
From ManuscriptFundedApplication Require Ports Replay Compact.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation sub W R k z x y:=(row W R Substitute[k;z;x;y]).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ap:=(binary TApp).
Local Abbreviation oldW e:=(e 1).
Local Abbreviation dstW e:=(e 5).
Local Abbreviation cap e:=(e 7).
Lemma narrow G W:derives G(Le(ArithmeticScopeCarrier.scope_limit W)(Board.width W)).
Proof.
 eapply transitive;[exact(ArithmeticStructuralCallBounds.first_call G Scope ArithmeticBinaryConstructors.PiNode W W W)|].
 apply ArithmeticDigitBounds.extend_left.
Qed.
Lemma ceilings G z B (le:derives G(Le z B)):
 (derives G(Le(ArithmeticScopeCarrier.scope_limit z)(Workspace.price B))*
  derives G(Le(ArithmeticShiftEnvelopes.limit z)(Workspace.price B)))%type.
Proof.
 split.
 - pose(h:=Workspace.pay G(ArithmeticScopeCarrier.scope_limit(Var 0))(fun _=>z) B ltac:(vm_compute;lia)(fun _=>le)).
   rewrite ArithmeticScopeCarrier.scope_limit_subst in h;exact h.
 - pose(h:=Workspace.pay G(ArithmeticShiftEnvelopes.limit(Var 0))(fun _=>z) B ltac:(vm_compute;lia)(fun _=>le)).
   rewrite ArithmeticShiftEnvelopes.limit_subst in h;exact h.
Qed.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Lemma scopes G W R C S (a:env) (old:derives G(RuleGraph.guard W R RuleGraph.application a))
 (M:derives G(model W R(Succ W)))(N:derives G(model C S(Succ C)))(room:derives G(Le(ArithmeticScopeCarrier.scope_limit W)C)):
 (derives G(row C S Scope[a 2;a 6])*derives G(row C S Scope[a 2;a 7])*derives G(row C S Scope[a 2;a 8]))%type.
Proof.
 unfold RuleGraph.guard in old;cbn[RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in old.
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in old.
 pose(copy:=fun op xs=>ArithmeticScopeCarrier.lift_fact G W C R S op xs room M N).
 assert(arg:derives G(row C S Scope[a 2;a 7]))by(apply copy;pull old).
 repeat split;[apply copy;pull old|exact arg|].
 eapply(ArithmeticSubstitutionScope.scope_substitute G W C R S(a 2)Zero(a 7)(a 5)(a 8)room M N(zero _ _));first[exact arg|pull old].
Qed.
Definition fit G w m A B f u bound (fd:derives G(Le(w 2)bound))(fc:derives G(Le(w 3)bound))
 (num:derives G(Le m bound))(dom:derives G(Le A bound))(fam:derives G(Le B bound))
 (fn:derives G(Le f bound))(arg:derives G(Le u bound))(result:derives G(Le(w 17)bound)):
 Workspace.small G(Ports.fresh w m A B f u)bound.
Proof. intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn[Ports.fresh CutAppChildren.app_regs nth];first[assumption|destruct i;apply zero|apply zero]. Qed.
Theorem select G e w a Y m A B lift f u S T
 (P:=Board.output(oldW e))(R:=e 6)
 (old:derives G(model(oldW e)(e 2)(Succ(oldW e))))(dst:derives G(model(dstW e)R(Succ(dstW e))))
 (oldguard:derives G(RuleGraph.guard(oldW e)(e 2)RuleGraph.application a))
 (bank:Rows.result G false(oldW e)(cap e)a(w 5)(w 4)m S T A B lift)
 (fee:derives G(Le(Workspace.price(cap e))(dstW e)))
 (tip:derives G(CutSpine.certified e(CutSpine.tip w)))
 (nrow:derives G(row(dstW e)R Natural[w 2;m]))(ctx:derives G(row(dstW e)R Context[m;w 3]))
 (d_eq:derives G(Eq(a 0)(w 0)))(D_eq:derives G(Eq(a 1)(w 1)))
 (name:derives G(Eq(tj(w 2)(w 3)(ap f u)(w 17))Y))
 (fn:derives G(sub(dstW e)R(w 5)(w 4)(a 6)f))(arg:derives G(sub(dstW e)R(w 5)(w 4)(a 7)u))
 (res:derives G(sub(dstW e)R(w 5)(w 4)(a 8)(w 17))):
 Replay.selected G true e w a Y m A B f u.
Proof.
 pose(C:=Board.width(oldW e)).
 destruct(scopes G _ _ C S a oldguard old(Rows.source bank)(narrow G(oldW e)))as [[sf su]sy].
 pose(recover:=fun x y (sc:derives G(row C S Scope[a 2;x]))(im:derives G(sub(dstW e)R(w 5)(w 4)x y))=>
 Compact.visible G C S P T(dstW e)R m(w 5)(w 4)x y(Rows.source bank)(Rows.target bank)dst(reflexive _ _)(Rows.cutoff bank)
  (Rows.scope bank)(two_equal _ _ _ _ _ _ _ _ (Rows.depth bank)(eq_reflexivity _ _)sc)im).
 pose(f':=recover _ _ sf fn);pose(u':=recover _ _ su arg);pose(y':=recover _ _ sy res).
 pose(fitP:=fun x (h:derives G(Le x P))=>transitive _ _ _ _ h(Rows.paid bank)).
 pose(PQ:=transitive _ _ _ _(Rows.paid bank)(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(cap e))fee)).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G P(dstW e)T R op xs PQ(Rows.target bank)dst).
 pose(nfit:=fitP _ (Workspace.field _ _ _ _ _ 0(Rows.target_scope bank))).
 pose(ufit:=fitP _ (Compact.output_bound _ _ _ _ _ _ _ u')).
 pose(Bfit:=fitP _ (Compact.output_bound _ _ _ _ _ _ _ (Rows.family bank))).
 pose(lims:=ceilings G P(cap e)(Rows.paid bank)).
 refine(Replay.Build_selected G true e w a Y m A B f u d_eq D_eq name _ _ fn (copy _ _(Rows.whole bank)) arg (copy _ _(Rows.domain bank))).
 - apply fit;[exact(CutAppBase.field _ _ _ 2 ltac:(lia)tip)|exact(CutAppBase.field _ _ _ 3 ltac:(lia)tip)|exact nfit|
   exact(fitP _ (Compact.output_bound _ _ _ _ _ _ _ (Rows.domain bank)))|exact Bfit|
   exact(fitP _ (Compact.output_bound _ _ _ _ _ _ _ f'))|exact ufit|exact(fitP _ (Compact.output_bound _ _ _ _ _ _ _ y'))].
 - exact(CutAppGuards.cut G false a P T(dstW e)R m(w 5)(w 4)lift(w 2)(w 3)Zero A B f u(w 17)Zero(cap e)
    (Board.guards_copy G false a C S P T(Rows.source bank)(Rows.target bank)(Rows.included G C)(Rows.guard bank))
    (Rows.target bank)dst(transitive _ _ _ _ (fst lims)fee)(transitive _ _ _ _ (snd lims)fee)
    (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 153 256 ltac:(lia)G(cap e))fee)
    (Rows.depth bank)(Rows.cutoff bank)(Rows.target_scope bank)(Rows.lift bank)(Rows.domain bank)(Rows.family bank)
    f' u' y'(eq_reflexivity _ _)nrow ctx(eq_reflexivity _ _)nfit ufit Bfit(eq_reflexivity _ _)).
Qed.
Print Assumptions select.
