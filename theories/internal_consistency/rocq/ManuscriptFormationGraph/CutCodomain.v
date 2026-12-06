(** The arbitrary codomain entry uses only the original body and operand
    certificates, their physical sizes/heights and the actual substitution.
    The initial destination context certificate is recovered from the operand. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutState CutCollect CutRequests CutCredit CutBranches CutWalk MeasuredRow GraftBudget ProductRows.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticOperationLeaves ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceTreeViews
 ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticModelCarrier
 ArithmeticTermTowerBounds ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticPairDeductions ArithmeticCallBounds ArithmeticTreeDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rr e op xs:=(fact(e 2)(Succ(e 1))op xs).
(* 12..18 hold d,D,A,successor depth code,u,B,grade. *)
Definition old (e:env):=tj(e 15)(ext(e 13)(e 14))(e 17)(U(e 18)).
Definition dest (e:env)y:=tj(e 12)(e 13)y(U(e 18)).
Definition context (e:env):=cj(e 12)(e 13).
Definition anchor (e:env) y j out base:=And(Eq j(old e))(And(Eq out(dest e y))(And(Eq base(context e))
 (rr e Substitute[Zero;e 16;e 17;y]))).
Definition start:=anchor(fun i=>Var(4+i))(Var 0)(Var 1)(Var 2)(Var 3).
Definition relation (opened:bool->formula)(cut:bool):=if cut then Or start(opened true) else opened false.
Lemma anchor_sub e y j out base l:subst_formula l(anchor e y j out base)=
 anchor(fun i=>st l(e i))(st l y)(st l j)(st l out)(st l base).
Proof. unfold anchor,old,dest,context,cj;cbn[subst_formula];rewrite !ProductRows.tj_sub,!ArithmeticTypedVariable.unary_subst,
 ArithmeticContextInsertionSyntax.binary_subst,ArithmeticCallSyntax.pair_subst,fact_subst;reflexivity. Qed.
Lemma ready_at G opened e y(sub:derives G(rr e Substitute[Zero;e 16;e 17;y])):
 derives G(CutRequests.match_frame(relation opened)true e y(old e)(dest e y)(context e)).
Proof. apply or_left;unfold start,RoundLogic.call;rewrite anchor_sub.
 exact(and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _(eq_reflexivity _ _)sub))). Qed.
Lemma bounded_relation op (small:forall b,bounded(op b)) b:bounded(relation op b).
Proof. destruct b;[apply bounded_or;[unfold start,anchor;repeat first[apply fact_bounded|apply bounded_and|constructor]|apply small]|apply small]. Qed.
Lemma old_ren e f:rn f(old e)=old(act f e).
Proof. unfold old;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma dest_ren e y f:rn f(dest e y)=dest(act f e)(rn f y).
Proof. unfold dest;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma ctx_ren e f:rn f(context e)=context(act f e).
Proof. unfold context,cj;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Definition window W R V H Q S b cap q d D A ds u B g U0 K:env:=
 fun i=>nth i[Q;W;R;V;H;Q;S;b;cap;q;tj d D u A;q;d;D;A;ds;u;B;g;U0;K]Zero.
Definition root_cost q h:=CutCredit.cut q q h.
Lemma fee G q h:derives G(Le(root_cost q h)(Recurrence.fee q h)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma below_charge G q h:derives G(Le h(root_cost q h)).
Proof. eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply left_equality with(s:=Mul(Succ Zero)h).
 - eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right].
 - apply ArithmeticProductComparison.left_monotone;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   change(derives G(Le(numeral 1)(numeral 2)));apply ArithmeticTreeDeductions.numeral_order;lia.
Qed.
Local Ltac part:=first[apply reflexive|lazymatch goal with |-derives _ (Le _ (pair_term ?a ?b))=>
 first[eapply transitive with(t:=a);[part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|
 eapply transitive with(t:=b);[part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]] end].
Lemma label_fields G W R c d D t T(row:derives G(fact R(Succ W)Tree[c;tj d D t T])):
 (derives G(Le d W)*derives G(Le D W)*derives G(Le T W))%type.
Proof. repeat split. all:eapply transitive;[|exact(Workspace.field _ _ _ _ _ 1 row)];unfold tj,unary;cbn[nth];part. Qed.
Lemma payload G g W (fit:derives G(Le(U g)W)):derives G(Le g W).
Proof. eapply transitive;[|exact fit];unfold unary;part. Qed.
Theorem from_family G opened X W R V H Q S b cap q d D A ds u B g U0 K c h y
 (e:=window W R V H Q S b cap q d D A ds u B g U0 K)
 (small:forall b,bounded(opened b))(sites:CutWalk.adapters(relation opened)X)(extra:derives G(subst_formula e X))
 (source:derives G(model W R(Succ W)))(fund:derives G(CutCollect.available e))(width:derives G(Le W b))
 (operand:derives G(rr e Tree[q;tj d D u A]))(family:derives G(rr e Tree[c;old e]))
 (measured:derives G(Depth.tree V H c h))(sub:derives G(rr e Substitute[Zero;u;B;y]))
 (paid:derives G(Le(root_cost q h)cap)):
 derives G(MeasuredRow.pack Q S V H(dest e y)(root_cost q h)).
Proof.
 pose(out:=and_left _ _ _ fund);pose(dim:=and_left _ _ _(and_right _ _ _ fund)).
 pose(f0:=and_right _ _ _(and_right _ _ _ fund));pose(price:=and_left _ _ _ f0).
 pose(WQ:=transitive _ _ _ _ width(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)price)).
 pose(capQ:=and_left _ _ _(and_right _ _ _(and_right _ _ _ f0))).
 pose(Dw:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ WQ)(and_left _ _ _(and_right _ _ _ f0))).
 pose(Qq:=Original.from_tree _ _ _ _ _ _ _ source dim Dw operand).
 assert(M:derives G(CutBranches.setup e))by exact(and_intro _ _ _ fund(and_intro _ _ _ source(and_intro _ _ _ operand Qq))).
 pose(wf:=ArithmeticTypedSourceContextOrigin.present G W R q ArithmeticTypedSourceContextOrigin.type_case d D(pair_term u A)source operand).
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ wf).
 intros J f p m pq src;rewrite MeasuredRow.ren,dest_ren.
 pose proof(m _ M)as N;rewrite CutBranches.setup_ren in N.
 pose proof(m _ source)as raw;rewrite model_rename in raw;pose proof(m _ dim)as depth;rewrite Depth.model_ren in depth.
 pose proof(m _ out)as dst;rewrite model_rename in dst.
 pose proof(m _ Dw)as dw;change(derives J(Le(Workspace.price(rn f W))(rn f V)))in dw.
 pose(pdep:=Original.from_tree _ _ _ _ _ _ _ raw depth dw src).
 pose(copy:=ArithmeticModelCarrier.original_fact _ _ _ _ _ Tree _ (m _ WQ)raw dst src).
 pose(qW:=Workspace.field _ _ _ _ _ 0 operand).
 pose(pb:=transitive _ _ _ _ pq(m _ (transitive _ _ _ _ qW(transitive _ _ _ _ width(ArithmeticTermTowerBounds.increasing 256 G b))))).
 assert(seed:derives J(CutState.stored(act f e)(context(act f e))p p)).
 { exact(and_intro _ _ _ (GraftBudget.raw _ _ p _ pb)(and_intro _ _ _ copy pdep)). }
 pose proof(m _ family)as body;rewrite fact_rename in body;cbn[map]in body;rewrite old_ren in body.
 pose proof(m _ measured)as ht;unfold Depth.tree in ht;rewrite DepthView.row_ren in ht.
 pose proof(m _ sub)as cut;rewrite fact_rename in cut;cbn[map]in cut.
 pose(params:=CutRequests.fields(rn f c)(old(act f e))(rn f h)(dest(act f e)(rn f y))(rn f y)p(context(act f e))p).
 pose(price0:=ArithmeticAdditionOrder.left_monotone _ _ _ (Mul(Add(numeral 2)(rn f q))(rn f h))pq).
 assert(input:derives J(CutState.ready(relation opened)true(act f e)params(rn f(root_cost q h))))by
   exact(CutRequests.assembled _ _ true _ _ _ _ _ _ _ _ _ _ (ready_at _ _ _ _ cut)body ht seed price0(m _ paid)).
 assert(sz:CutRequests.fit J(act f e)params).
 { assert(toQ:forall x,derives J(Le x(rn f W))->derives J(Le x(rn f Q)))by(intros; eapply transitive;[eassumption|exact(m _ WQ)]).
   assert(hq:derives J(Le(rn f h)(rn f Q))).
   { eapply transitive;[|exact(transitive _ _ _ _ (m _ paid)(m _ capQ))].
     exact(below_charge J (rn f q)(rn f h)). }
   assert(label:derives J(Le(dest(act f e)(rn f y))(rn f Q))).
   { pose(reg:=fun i=>nth i[rn f d;rn f D;rn f y;rn f g]Zero).
     assert(L:Workspace.small J reg(rn f b)).
     { intros [|[|[|[|i]]]];try (destruct i;apply zero). all:eapply transitive;[|exact(m _ width)].
       all:first[exact(Workspace.field _ _ _ _ _ 3 cut)|exact(m _ (fst(fst(label_fields _ _ _ _ _ _ _ _ operand))))|
        exact(m _ (snd(fst(label_fields _ _ _ _ _ _ _ _ operand))))|
        exact(m _ (payload _ _ _ (snd(label_fields _ _ _ _ _ _ _ _ family))))]. }
     pose(D0:=Workspace.pay J (tj(Var 0)(Var 1)(Var 2)(U(Var 3)))reg _ ltac:(vm_compute;lia)L).
     rewrite ProductRows.tj_sub,ArithmeticTypedVariable.unary_subst in D0;eapply transitive;[exact D0|exact(m _ price)]. }
   intros [|[|[|[|[|[|[|[|i]]]]]]]] idx;try lia;
   first[exact label|exact hq|exact(Workspace.field _ _ _ _ _ 0 copy)|exact(Workspace.field _ _ _ _ _ 1 copy)|
     apply toQ;first[exact(Workspace.field _ _ _ _ _ 0 body)|exact(Workspace.field _ _ _ _ _ 1 body)|exact(Workspace.field _ _ _ _ _ 3 cut)]]. }
 pose proof(m _ extra)as E;rewrite ArithmeticFormulaActions.rename_subst_formula in E.
 pose(answer:=CutWalk.run _ _ X true _ _ _ (bounded_relation _ small) sites E N sz input).
 eapply(CutState.take _ _ _ _ _ answer);intros C l tree k move written lim;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ tree k(and_left _ _ _(and_right _ _ _ written))(and_right _ _ _(and_right _ _ _ written))lim).
Qed.
Print Assumptions from_family.
