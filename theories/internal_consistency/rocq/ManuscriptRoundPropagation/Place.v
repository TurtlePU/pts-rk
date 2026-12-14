From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFactTransport ArithmeticOrderDifference ArithmeticFormulaActions.
From ManuscriptArithmeticPass Require RawViews Workspace DegreeProgram.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From ManuscriptRoundPropagation Require Export Site.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Opaque Resources.service Resources.store.

Definition layout (a:env)v k q (b:env):=fields(front 6 a++[v;k;q]++front 8 b)(fun _=>Zero).
Definition register G e p i y a v k b q
 (ba:forall j,j<6->derives G(Le(a j)(pool e)))(eq:derives G(Eq y(record_code a)))
 (sel:derives G(selected e i v))(vb:derives G(Le v(pool e)))(w:derives G(Le(a 0)v))
 (rem:derives G(remaining(e 0)i k))(B:Bank.small G b v)(M:derives G(Bank.models b))(E:derives G(Bank.evidence p b q(a 2)(a 3)k)):
 derives G(packet e p i y).
Proof.
 pose(c:=layout a v k q b).
 assert(qb:derives G(Le q v)) by (eapply transitive;[exact(Workspace.field _ _ _ _ _ 3 (and_left _ _ _ (and_left _ _ _ E)))|apply B;lia]).
 assert(kb:derives G(Le k v)) by (eapply transitive;[exact(Workspace.field _ _ _ _ _ 3 (and_right _ _ _ E))|apply B;lia]).
 apply(Payload.write _ _ _ _ _ c).
 - intros j hj;destruct j as [|[|[|[|[|[|j]]]]]];try solve[apply (ba 0);lia|apply (ba 1);lia|apply (ba 2);lia|apply (ba 3);lia|apply (ba 4);lia|apply (ba 5);lia].
   eapply transitive;[|exact vb]. destruct j as [|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]];try lia;
   first[apply reflexive|exact kb|exact qb|apply(B 0);lia|apply(B 1);lia|apply(B 2);lia|apply(B 3);lia|apply(B 4);lia|apply(B 5);lia|apply(B 6);lia|apply(B 7);lia].
 - apply and_intro;[exact eq|apply and_intro;[exact sel|apply and_intro;[exact w|apply and_intro;[exact rem|]]]].
   apply and_intro;[apply and_intro;[apply(B 0);lia|apply and_intro;[apply(B 2);lia|apply and_intro;[apply(B 4);lia|apply(B 6);lia]]]|].
   (* The two rows and the four models read only the first eight registers. *)
   exact(and_intro _ _ _ M E).
Qed.
Record space G e i y a v (b:env):={
 fields_paid:forall j,j<6->derives G(Le(a j)(pool e)); physical_digit:derives G(Eq y(record_code a));
 selected_digit:derives G(selected e i v); in_pool:derives G(Le v(pool e)); width_paid:derives G(Le(a 0)v);
 bank_paid:Bank.small G b v; installed:derives G(Bank.models b)
}.
Definition extend G J f e i y a v b (m:ArithmeticSourceModelWitnesses.extends G J f)(P:space G e i y a v b):
 space J(mapped(rn f)e)(rn f i)(rn f y)(mapped(rn f)a)(rn f v)(mapped(rn f)b).
Proof. destruct P as [ba eq sel vb w B M];constructor;[intros;exact(m _ (ba _ H))| | |exact(m _ vb)|exact(m _ w)|intros j hj;exact(m _ (B j hj))|].
 - pose proof(m _ eq)as E;cbn [rename_formula] in E;rewrite record_ren in E;exact E.
 - rewrite <-selected_ren;exact(m _ sel).
 - rewrite <-Actions.models_ren;exact(m _ M).
Defined.
Definition finish G e p i y a v k b (P:space G e i y a v b)(rem:derives G(remaining(e 0)i k))
 (E:derives G(Actions.consequence p b(a 2)(a 3)k)):derives G(packet e p i y).
Proof.
 eapply(Actions.open_output _ _ _ _ _ _ (and_left _ _ _ E));intros J f m q Q;rewrite packet_ren.
 destruct(extend _ _ _ _ _ _ _ _ _ m P)as [ba eq sel vb w B M].
 eapply(register _ _ _ _ _ (mapped(rn f)a) _ (rn f k)(mapped(rn f)b)q ba eq sel vb w (m _ rem) B M).
 unfold Bank.evidence;apply and_intro;[exact Q|]. pose proof(m _ (and_right _ _ _ E))as cap;unfold DegreeCaps.cap in cap;rewrite fact_rename in cap;exact cap.
Qed.

