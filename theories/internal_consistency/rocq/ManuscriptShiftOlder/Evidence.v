From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticBinaryConstructors.
From ManuscriptShiftComparison Require Independent Offset.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptLookupFull Require Rows.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row q R op xs:=(fact R(Succ q)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition result W R x i y j:=And(row W R Shift[Zero;x;y])(Eq i j).
Lemma moved W R x i y j f:rename_formula f(result W R x i y j)=result(rn f W)(rn f R)(rn f x)(rn f i)(rn f y)(rn f j).
Proof. unfold result;cbn [rename_formula];rewrite fact_rename;reflexivity. Qed.
Record data G t tags q R V H d C X dn D Y p h n u cap K x l left i right j:Type:=Data {
 world:Agreement.trace G t tags; local:Independent.local G t q R V H cap;
 prior:derives G(Rows.rows q R V H(tj d C X(U u))cap p h K x l);
 number:derives G(row q R Natural[d;n]); successor:derives G(row q R Natural[dn;Succ n]);
 before:FormationChoice.selected G t tags d C X left i;
 after:FormationChoice.selected G t tags dn D Y right j;
 output_room:le G(Offset.bill q)(t 0)
}.
Definition input G t tags q R V H (a:env) u cap K x l left i right j:=
 data G t tags q R V H(a 0)(a 1)(a 9)(a 3)(ext(a 1)(a 4))(a 13)(a 11)(a 12)(a 2)u cap K x l left i right j.
Lemma move G J f t tags q R V H a u cap K x l left i right j (m:mv G J f)
 (D:input G t tags q R V H a u cap K x l left i right j):
 input J(act f t)(rn f tags)(rn f q)(rn f R)(rn f V)(rn f H)(act f a)(rn f u)(rn f cap)(rn f K)(rn f x)(rn f l)
 (rn f left)(rn f i)(rn f right)(rn f j).
Proof.
 destruct D as [tr loc rows num next a0 b0 paid]. destruct loc as [raw dim rw dw ht].
 constructor.
 - exact(Grade.trace_move _ _ _ _ _ m tr).
 - constructor;[pose proof(m _ raw)as v;rewrite model_rename in v;exact v|pose proof(m _ dim)as v;rewrite Depth.model_ren in v;exact v|exact(m _ rw)|exact(m _ dw)|exact(m _ ht)].
 - pose proof(m _ rows)as r;unfold Rows.rows,Rows.tags,MeasuredRow.body,Depth.tree in r;cbn [rename_formula]in r;
   rewrite fact_rename,DepthView.row_ren,TagInductionRules.model_ren,TagPackets.formula_ren in r;
   cbn[map]in r;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in r;exact r.
 - pose proof(m _ num)as r;rewrite fact_rename in r;exact r.
 - pose proof(m _ next)as r;rewrite fact_rename in r;exact r.
 - exact(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m a0).
 - pose proof(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m b0)as r;rewrite ArithmeticBinaryConstructors.binary_rename in r;exact r.
 - pose proof(m _ paid)as r;cbn [rename_formula]in r;rewrite Offset.bill_ren in r;exact r.
Qed.
Print Assumptions move.
