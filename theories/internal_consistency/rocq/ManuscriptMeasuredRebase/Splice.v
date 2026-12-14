(** Feed independently recovered original typing witnesses into the measured
    cut. The selected keys need not be bounded by the height allowance. *)
From Stdlib Require Import List.
From ManuscriptMeasuredRebase Require Cut.
From ManuscriptMeasuredRoot Require Start Root Intake Endpoint.
From ManuscriptMeasuredCut Require Planning.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFormationGraph Require CutCredit MeasuredRow.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticAdditionOrder ArithmeticProductComparison
 ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticCallSyntax.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition seed (a:env):=cj(a 0)(a 1).
Record site G W R V H (a:env):Type:=Site {
 raw:derives G(model W R(Succ W)); dim:derives G(Depth.model V H);
 number:derives G(row W R Natural[a 0;a 2]);context:derives G(row W R Context[a 2;a 1]);
 scope:derives G(row W R Scope[a 2;a 5]);successor:derives G(row W R Natural[a 3;Succ(a 2)]);
 term_cut:derives G(row W R Substitute[Zero;a 5;a 6;a 8]);type_cut:derives G(row W R Substitute[Zero;a 5;a 7;a 9])
}.
Lemma moved G J f W R V H a(m:mv G J f)(D:site G W R V H a):site J(rn f W)(rn f R)(rn f V)(rn f H)(act f a).
Proof. destruct D;constructor;
 match goal with d:derives G _|-_=>idtac end;
 repeat match goal with d:derives G _|-_=>let x:=fresh in pose proof(m _ d)as x;clear d;
   first[rewrite model_rename in x|rewrite Depth.model_ren in x|rewrite fact_rename in x];cbn[map rename_term]in x end;assumption.
Qed.
Lemma widen G W R V H j x y (old:derives G(MeasuredRow.pack W R V H j x))(xy:le G x y):
 derives G(MeasuredRow.pack W R V H j y).
Proof.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ old);intros J f p h m tree dep ht;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ p h tree dep(transitive _ _ _ _ ht(m _ xy))).
Qed.
Lemma mono G hs hu hb a b c (p:le G hs a)(q:le G hu b)(r:le G hb c):
 le G(CutCredit.cut hs hu hb)(CutCredit.cut a b c).
Proof. unfold CutCredit.cut;eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact p|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;[apply ArithmeticAdditionOrder.right_monotone|];assumption.
Qed.
Lemma seed_ren a f:rn f(seed a)=seed(act f a).
Proof. unfold seed,cj;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Section Apply.
Context {G W R V H a}(D:site G W R V H a) {cap S T K}
 (models:derives G(Three.models(Start.raw_width W cap)(Start.depth_width W cap)(Board.U W)S T K))
 (room:le G V(Start.raw_width W cap)).
Lemma write pc hc cu hu cb hb h0 h1 h2
 (ctx:derives G(row W R Tree[pc;seed a]))(ch:derives G(Depth.tree V H pc hc))
 (arg:derives G(row W R Tree[cu;Intake.operand a]))(ah:derives G(Depth.tree V H cu hu))
 (body:derives G(row W R Tree[cb;Intake.body a]))(bh:derives G(Depth.tree V H cb hb))
 (cbound:le G hc h0)(ubound:le G hu h1)(bbound:le G hb h2)(paid:le G(CutCredit.cut h0 h1 h2)cap):
 derives G(MeasuredRow.pack(Start.raw_width W cap)S(Start.depth_width W cap)T(Intake.result a)(CutCredit.cut h0 h1 h2)).
Proof.
 destruct D as [raw dim n ctx0 sc sn x t].
 pose(d:=Intake.Data G W R V H a cu hu cb hb cu Intake.Origin.type_case (pair_term(a 5)(a 4))
  raw dim arg arg ah body bh n ctx0 sc sn x t).
 pose(bound:=mono _ _ _ _ _ _ _ cbound ubound bbound).
 exact(widen _ _ _ _ _ _ _ _ (Cut.at_seed d cap S T K pc hc models room(transitive _ _ _ _ bound paid)ctx ch)bound).
Qed.
End Apply.

Local Ltac carry m x:=let y:=fresh in pose proof(m _ x)as y;
 repeat first[rewrite MeasuredRow.ren in y|rewrite fact_rename in y|rewrite Root.q_ren in y|
 rewrite Root.v_ren in y|rewrite seed_ren in y|rewrite Intake.operand_ren in y|rewrite Intake.body_ren in y|
 rewrite Intake.result_ren in y|rewrite Depth.model_ren in y|progress cbn [map rename_term rename_formula]in y];exact y.
Lemma bank_move G J f W cap S T K(m:mv G J f)
 (bank:derives G(Three.models(Start.raw_width W cap)(Start.depth_width W cap)(Board.U W)S T K)):
 derives J(Three.models(Start.raw_width(rn f W)(rn f cap))(Start.depth_width(rn f W)(rn f cap))(Board.U(rn f W))(rn f S)(rn f T)(rn f K)).
Proof.
 pose proof(m _ bank)as b;unfold Three.models in b;cbn [rename_formula]in b.
 rewrite model_rename,Depth.model_ren,ArithmeticOffsetShiftProgram.model_rename,Root.q_ren,Root.v_ren in b.
 unfold Board.U in b;rewrite Allocate.images_ren in b;exact b.
Qed.
Local Ltac dest:=rewrite MeasuredRow.ren,Root.q_ren,Root.v_ren,Intake.result_ren.
Theorem body G W R V H a cap S T K pc hc cu hu h0 h1 h2
 (D:site G W R V H a)(bank:derives G(Three.models(Start.raw_width W cap)(Start.depth_width W cap)(Board.U W)S T K))
 (room:le G V(Start.raw_width W cap))(p:le G(CutCredit.cut h0 h1 h2)cap)
 (ctx:derives G(row W R Tree[pc;seed a]))(ch:derives G(Depth.tree V H pc hc))(cbound:le G hc h0)
 (arg:derives G(row W R Tree[cu;Intake.operand a]))(ah:derives G(Depth.tree V H cu hu))(ubound:le G hu h1)
 (b:derives G(MeasuredRow.pack W R V H(Intake.body a)h2)):
 derives G(MeasuredRow.pack(Start.raw_width W cap)S(Start.depth_width W cap)T(Intake.result a)(CutCredit.cut h0 h1 h2)).
Proof.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ b);intros J f key h m tree height cost;dest.
 rewrite Intake.body_ren in tree. eapply(write (moved _ _ _ _ _ _ _ _ m D)(bank_move _ _ _ _ _ _ _ _ m bank));
 first[exact tree|exact height|exact cost|exact(m _ p)|exact(m _ cbound)|exact(m _ ubound)|carry m room|carry m ctx|carry m arg|
 unfold Depth.tree,Depth.row in *;first[carry m ch|carry m ah]].
Qed.
Theorem operand G W R V H a cap S T K pc hc h0 h1 h2
 (D:site G W R V H a)(bank:derives G(Three.models(Start.raw_width W cap)(Start.depth_width W cap)(Board.U W)S T K))
 (room:le G V(Start.raw_width W cap))(p:le G(CutCredit.cut h0 h1 h2)cap)
 (ctx:derives G(row W R Tree[pc;seed a]))(ch:derives G(Depth.tree V H pc hc))(cbound:le G hc h0)
 (u:derives G(MeasuredRow.pack W R V H(Intake.operand a)h1))(b:derives G(MeasuredRow.pack W R V H(Intake.body a)h2)):
 derives G(MeasuredRow.pack(Start.raw_width W cap)S(Start.depth_width W cap)T(Intake.result a)(CutCredit.cut h0 h1 h2)).
Proof.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ u);intros J f key h m tree height cost;dest.
 rewrite Intake.operand_ren in tree. eapply(body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (moved _ _ _ _ _ _ _ _ m D)(bank_move _ _ _ _ _ _ _ _ m bank));
 first[exact tree|exact height|exact cost|exact(m _ p)|exact(m _ cbound)|carry m room|carry m ctx|carry m b|
 unfold Depth.tree,Depth.row in *;carry m ch].
Qed.
Print Assumptions operand.
