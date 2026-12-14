(** Retain the full-tag observation on the selected proof produced by the
    two-cut beta frame. The body classifier can be an arbitrary term. *)
From ManuscriptFullCutApplication Require Physical.
From ManuscriptFullCutObserver Require Tables Schema.
From ManuscriptShiftInduction Require Selected.
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutRequests CutState CutCollect CutBranches CutWalk CutCredit
 CutCodomain GraftBudget MeasuredRow.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFormationHeight Require Depth DepthView Original.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticCallArguments ArithmeticAdditionOrder
 ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticDigitBounds.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition price (e:env) h:=CutCredit.cut(e 9)(e 11)h.

Theorem at_frame G e c h j y tape
 (observers:derives G(subst_formula e Tables.X))
 (setup:derives G(CutBranches.setup e))(ambient:derives G(Inputs.ambient e))
 (body:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))(depth:derives G(Depth.tree(e 3)(e 4)c h))
 (cap:le G(price e h)(e 8))(hcap:le G h(e 8))
 (frame:derives G(CutRequests.match_frame Frame.rel true e tape j y(CutCodomain.context e)))
 (target:le G y(e 0))(tape_size:le G tape(e 0)):
 derives G(Selected.answer ManuscriptFullCutObserver.Schema.K e c j y(price e h)).
Proof.
 pose(geo:=and_left _ _ _ ambient). pose(av:=and_left _ _ _ setup).
 pose(raw:=and_left _ _ _(and_right _ _ _ setup)).
 pose(dst:=and_left _ _ _ av). pose(dim:=and_left _ _ _(and_right _ _ _ av)).
 assert(wb:le G(e 1)(e 7))by(part geo).
 assert(bq:le G(Workspace.price(e 7))(e 5))by(part av).
 assert(qv:le G(Workspace.price(e 5))(e 3))by(part av).
 assert(sq:le G(e 8)(e 5))by(part av).
 assert(same:derives G(Eq(e 0)(e 5)))by(part geo).
 pose(wq:=transitive _ _ _ _ wb(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(e 7))bq)).
 pose(wv:=transitive _ _ _ _(ArithmeticTermTowerBounds.monotone 256 _ _ _ wq)qv).
 pose(q0:=fun v (leq:le G v(e 5))=>right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ same)leq).
 pose(arg:=and_left _ _ _(and_right _ _ _(and_right _ _ _ setup))).
 pose(op:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)
   (and_left _ _ _(and_right _ _ _(and_right _ _ _ geo)))arg).
 pose(ctx:=ArithmeticTypedSourceContextOrigin.present G(e 1)(e 2)(e 9)
  ArithmeticTypedSourceContextOrigin.type_case(e 12)(e 13)(pair_term(e 16)(e 14))raw op).
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ ctx);intros J f p m pq src.
 pose proof(m _ raw)as srcmodel;rewrite model_rename in srcmodel.
 pose proof(m _ dst)as out;rewrite model_rename in out.
 pose proof(m _ dim)as dm;rewrite Depth.model_ren in dm.
 pose proof(m _ wv)as dv;change(le J(Workspace.price(rn f(e 1)))(rn f(e 3)))in dv.
 pose(actual:=ManuscriptFormationHeight.Original.from_tree _ _ _ _ _ _ _ srcmodel dm dv src).
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ Tree _ (m _ wq)srcmodel out src).
 pose(bound:=transitive _ _ _ _ pq(m _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 arg)
    (transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G(e 7)))))).
 assert(seed:derives J(CutState.stored(act f e)(CutCodomain.context(act f e))p p))
  by exact(and_intro _ _ _ (GraftBudget.raw _ _ p _ bound)(and_intro _ _ _ copy actual)).
 pose proof(m _ frame)as link;unfold CutRequests.match_frame in link;rewrite RoundLogic.call_ren in link;
 cbn [map] in link;rewrite CutCodomain.ctx_ren in link.
 pose proof(m _ body)as b;rewrite fact_rename in b.
 pose proof(m _ depth)as ht;unfold Depth.tree in ht;rewrite DepthView.row_ren in ht.
 pose(v:=CutRequests.fields(rn f c)(rn f j)(rn f h)(rn f y)(rn f tape)p(CutCodomain.context(act f e))p).
 pose(charge:=ArithmeticAdditionOrder.left_monotone _ _ _ (Mul(Add(numeral 2)(rn f(e 11)))(rn f h))pq).
 assert(ready:derives J(CutState.ready Frame.rel true(act f e)v(rn f(price e h))))
  by exact(CutRequests.assembled _ _ true _ _ _ _ _ _ _ _ _ _ link b ht seed charge(m _ cap)).
 assert(fit:CutRequests.fit J(act f e)v).
 { intros [|[|[|[|[|[|[|[|i]]]]]]]] idx;try lia;unfold v,CutRequests.fields;cbn[nth].
   all:first[exact(m _ (q0 _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 body)wq)))|
    exact(m _ (q0 _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 body)wq)))|
    exact(m _ (q0 _ (transitive _ _ _ _ hcap sq)))|exact(m _ target)|exact(m _ tape_size)|
    eapply right_equality;[exact(ArithmeticEquality.symmetry _ _ _ (m _ same))|
    first[exact(Workspace.field _ _ _ _ _ 0 copy)|exact(Workspace.field _ _ _ _ _ 1 copy)]]]. }
 pose proof(m _ setup)as S;rewrite CutBranches.setup_ren in S.
 pose proof(m _ ambient)as M;rewrite <-Inputs.applied,ArithmeticFormulaActions.rename_subst_formula in M.
 pose proof(m _ observers)as banks;rewrite ArithmeticFormulaActions.rename_subst_formula in banks.
 rewrite Inputs.applied in M. rewrite Selected.moved.
 exact(ManuscriptFullCutApplication.Physical.worker J(act f e)v(rn f(price e h)) banks M S fit ready).
Qed.
Print Assumptions at_frame.
