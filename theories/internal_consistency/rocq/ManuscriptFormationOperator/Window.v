(** The old typing premises live in the source checker. The measured
    operator can use an independently chosen raw checker and depth graph. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOperator Require Application Packet Tiles.
From ManuscriptFormationGraph Require CutApplication CutCollect CutWalk RuleGraph MeasuredRow.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedReplay Require Dispatch.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticIteratedEnvironmentBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw B R:=(model B R(Succ B)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Theorem consume G W0 R0 W R V H Q S b U K a p q (c:=Application.code a p q)
 (base:=CutApplication.fixed W R V H Q S b c U K)(rest:Dispatch.remaining)
 (src:derives G(raw W0 R0))(dst:derives G(raw W R))(w0:le G W0 W)(wv:le G W V)
 (fund:derives G(CutCollect.available base))(fees:derives G(Fees.conditions base))
 (off:derives G(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)))
 (gd:derives G(RuleGraph.guard W0 R0 RuleGraph.application a))
 (op:derives G(Packet.typed W(a 0)(a 1)(binary TPi(a 4)(a 5))p))
 (arg:derives G(fact R0(Succ W0)Tree[q;tj(a 0)(a 1)(a 7)(a 4)])):
 derives G(CutApplication.result W Q S V H(a 0)(a 1)(a 8)c).
Proof.
 eapply(Packet.read _ _ _ _ _ _ _ op);intros J f m t fits payload.
 unfold Packet.data in payload;rewrite ArithmeticBinaryConstructors.binary_rename in payload.
 rewrite CutApplication.result_ren;unfold c;rewrite Application.code_ren.
 pose proof(m _ gd)as guard;unfold RuleGraph.guard in guard;rewrite CutWalk.values_ren in guard.
 pose proof(m _ arg)as operand;rewrite fact_rename in operand;cbn [rename_term map] in operand;rewrite ArithmeticTypedSourceTreeViews.tj_rename in operand.
 pose proof(m _ off)as offset;rewrite ArithmeticOffsetShiftProgram.model_rename in offset.
 pose proof(m _ fees)as bill;unfold base in bill;rewrite Fees.moved in bill.
 change(derives J(Fees.conditions(CutApplication.fixed(rn f W)(rn f R)(rn f V)(rn f H)(rn f Q)(rn f S)(rn f b)(rn f c)(rn f U)(rn f K))))in bill.
 pose proof(m _ fund)as funding;unfold base in funding;rewrite CutApplication.fixed_resources in funding.
 unfold c in bill,funding;rewrite Application.code_ren in bill,funding.
 pose proof(m _ src)as s;rewrite model_rename in s.
 pose proof(m _ dst)as r;rewrite model_rename in r.
 exact(Application.with_grade J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (act f a)(t 4) _ _ rest s(and_left _ _ _ payload)
  (and_left _ _ _(and_right _ _ _ payload))r(m _ w0)(fits 0 ltac:(lia))
  (transitive _ _ _ _ (fits 2 ltac:(lia))(m _ wv))funding bill offset guard(and_right _ _ _(and_right _ _ _ payload))operand).
Qed.
Theorem publish G F W R V H z d D T c
 (src:derives G(raw W R))(dim:derives G(Depth.model V H))
 (fz:le G F z)(wz:le G W z)(rz:le G R z)(vz:le G V z)(hz:le G H z)
 (formed:derives G(CutApplication.result F W R V H d D T c)):derives G(Packet.typed z d D T c).
Proof.
 eapply(Application.read _ _ _ _ _ _ _ _ _ _ _ formed);intros J f m g fit rows;rewrite Packet.moved.
 pose(a:=fun i=>nth i[rn f W;rn f R;rn f V;rn f H;g]Zero).
 apply(Packet.put _ _ _ _ _ _ a).
 - intros [|[|[|[|[|i]]]]] bound;try lia;cbn [a nth];
   first[exact(m _ wz)|exact(m _ rz)|exact(m _ vz)|exact(m _ hz)|exact(transitive _ _ _ _ fit(m _ fz))].
 - pose proof(m _ src)as raw';rewrite model_rename in raw'.
   pose proof(m _ dim)as dim';rewrite Depth.model_ren in dim'.
   exact(and_intro _ _ _ raw'(and_intro _ _ _ dim' rows)).
Qed.
Print Assumptions consume.
Print Assumptions publish.
