(** Bounded witnesses for the changed rule registers. Reading this packet
    needs only the target tip fields to fit the same syntax allowance. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticCallSyntax ArithmeticCheckerRules ArithmeticLocalAssignments ArithmeticSubstitutionComposition
 ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticTypedSourceTreeViews ArithmeticClauseInvariant.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppChildren CutAppBase CutPlan RuleGraph ProductRows.
From ManuscriptFundedApplication Require Ports Replay.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ap:=(binary TApp).
Local Abbreviation node:=RuleGraph.application.
Definition payload mode (e:env) d D A B t u d0 D0 d1 D1 k z y Y m C K fn arg:=
 let image:=CutSpine.act_term mode e k z in
 And(Le y(e 7))(And(Eq d d0)(And(Eq D D0)(And(Eq(tj d1 D1(ap fn arg)y)Y)
 (And(RuleGraph.guard(e 5)(e 6)node(CutAppChildren.app_regs d1 D1 m C K fn arg y))
 (And(image t fn)(And(image(pi A B)(pi C K))(And(image u arg)(image A C)))))))).
Definition fields_of(w a:env) Y:=[a 0;a 1;a 4;a 5;a 6;a 7;w 0;w 1;w 2;w 3;w 5;w 4;w 17;Y].
Definition template mode:=payload mode(fun i=>Var(19+i))(Var 5)(Var 6)(Var 7)(Var 8)(Var 9)(Var 10)
 (Var 11)(Var 12)(Var 13)(Var 14)(Var 15)(Var 16)(Var 17)(Var 18)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Definition result mode (e w a:env) Y:=locals 5(e 7)(template mode)(fields_of w a Y)e.
Lemma result_ren mode e w a Y f:rename_formula f(result mode e w a Y)=result mode(act f e)(act f w)(act f a)(rn f Y).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Lemma literal mode e w a Y v:RoundLogic.call(template mode)(front 5 v++fields_of w a Y)e=
 payload mode e(a 0)(a 1)(a 4)(a 5)(a 6)(a 7)(w 0)(w 1)(w 2)(w 3)(w 5)(w 4)(w 17)Y(v 0)(v 1)(v 2)(v 3)(v 4).
Proof.
 destruct mode;unfold RoundLogic.call,template,payload,CutSpine.act_term,ArithmeticOffsetShiftProgram.fact,RuleGraph.guard;
 cbn[subst_formula];rewrite ProductRows.tj_sub,!ArithmeticContextInsertionSyntax.binary_subst,!fact_subst,ArithmeticLocalAssignments.values_subst.
 all:cbn[RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application make
 ArithmeticHornProofs.premises map];rewrite !ArithmeticCallSyntax.invoke_subst;cbn [map subst_term];reflexivity.
Qed.
Theorem put G mode e w a Y m A B f u (data:Replay.selected G mode e w a Y m A B f u):
 derives G(result mode e w a Y).
Proof.
 destruct data as [d D name size gd fn prod arg dom].
 pose(v:=fun i=>nth i[m;A;B;f;u]Zero).
 eapply(RoundLogic.introduce G 5 _ _ _ _ v).
 - intros [|[|[|[|[|i]]]]] idx;try lia;first[exact(size 2)|exact(size 4)|exact(size 5)|exact(size 6)|exact(size 7)].
 - change(derives G(RoundLogic.call(template mode)(front 5 v++fields_of w a Y)e));rewrite literal.
   apply and_intro;[exact(size 8)|].
   exact(and_intro _ _ _ d(and_intro _ _ _ D(and_intro _ _ _ name(and_intro _ _ _ gd(and_intro _ _ _ fn(and_intro _ _ _ prod(and_intro _ _ _ arg dom))))))).
Qed.
Theorem read G mode e w a Y Z (tip:derives G(CutSpine.certified e(CutSpine.tip w)))
 (out:derives G(result mode e w a Y))
 (use:forall J f,mv G J f->forall m A B fn arg,Replay.selected J mode(act f e)(act f w)(act f a)(rn f Y)m A B fn arg->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(nd:=CutAppBase.field _ _ _ 2 ltac:(lia)tip);pose(cx:=CutAppBase.field _ _ _ 3 ltac:(lia)tip).
 eapply(RoundLogic.eliminate _ _ _ _ _ _ _ out);intros J f mv0 v fits rows.
 change(derives J(RoundLogic.call(template mode)(front 5 v++fields_of(act f w)(act f a)(rn f Y))(act f e)))in rows;rewrite literal in rows.
 apply(use J f mv0 (v 0)(v 1)(v 2)(v 3)(v 4)).
 unfold payload in rows;do 8 match type of rows with derives J(And ?x ?y)=>let h:=fresh "part" in
 pose proof(and_left _ _ _ rows)as h;let t:=fresh "tail" in pose proof(and_right _ _ _ rows)as t;clear rows;rename t into rows end.
 constructor;try assumption.
 intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];first[exact(mv0 _ nd)|exact(mv0 _ cx)|assumption|apply zero|
 exact(fits 0 ltac:(lia))|exact(fits 1 ltac:(lia))|exact(fits 2 ltac:(lia))|exact(fits 3 ltac:(lia))|exact(fits 4 ltac:(lia))|destruct i;apply zero].
Qed.
