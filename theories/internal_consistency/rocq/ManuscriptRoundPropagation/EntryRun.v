From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFactTransport ArithmeticOrderDifference ArithmeticFormulaActions.
From ManuscriptArithmeticPass Require RawViews Workspace DegreeProgram.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From PTSrk.SelfConsistency Require Import ArithmeticTowerRowSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticWorkerBodyEnvironment.
From ManuscriptPassSize Require RankWindow LiteralStages.
From ManuscriptPassRounds Require RoundSource.
From ManuscriptRoundPropagation Require Export Iteration.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Opaque Resources.service Resources.store Room.raw Room.six Room.marks Bank.models Bank.evidence.

Local Notation l:=and_left. Local Notation r:=and_right.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition physical G j v (I:derives G(RoundRun.input j v)):
 forall k,k<6->derives G(Le(RoundRun.initial j v k)(pool(params j))).
Proof.
 pose(e:=params j);pose(sel:=RoundSlot.first G e v (l _ _ _ (r _ _ _ I))).
 pose(last:=l _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ I)))).
 pose(node:=ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ (l _ _ _ I)(transitive _ _ _ _ (index_mono G e Zero(RoundRun.length j)(zero _ _))last)).
 pose(vb:=l _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ node sel)).
 pose(W:=transitive _ _ _ _ (l _ _ _ (r _ _ _ (r _ _ _ I))) vb).
 assert(w:derives G(Le(RoundRun.width j)(pool e))) by (eapply transitive;[exact W|apply ArithmeticAdditionCancellation.extend_right]).
 pose(A:=r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ I))))).
 intros [|[|[|[|[|[|k]]]]]] hk;try lia;[exact w|apply ArithmeticDigitBounds.extend_left| | |apply zero|apply zero].
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 (l _ _ _ (r _ _ _ A))) w).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 (r _ _ _ (r _ _ _ A))) w).
Qed.
Definition at_digit (hold:Actions.preserve_positive)(lower:Actions.lower_peak)
 G j v (p b:env) q (I:derives G(RoundRun.input j v))(B:Bank.small G b v)(M:derives G(Bank.models b))
 (E:derives G(Bank.evidence p b q(RoundRun.subject j)(RoundRun.labels j)(p 5)))
 (len:derives G(Eq(RoundRun.length j)(Succ(p 5))))(lo:derives G(Eq(RoundRun.low j)Zero))(depth:derives G(Eq(RoundRun.depth j)(p 0)))
 (tape:derives G(RoundRun.result j)):derives G(Iteration.result(params j)p).
Proof.
 pose(e:=params j);pose(sel:=RoundSlot.first G e v (l _ _ _ (r _ _ _ I))).
 pose(last:=l _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ I)))).
 pose(node:=ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ (l _ _ _ I)(transitive _ _ _ _ (index_mono G e Zero(RoundRun.length j)(zero _ _))last)).
 pose(vb:=l _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ node sel)).
 pose(B0:=physical G j v I).
 apply(Iteration.from_run hold lower _ e p).
 - apply and_intro;[exact(l _ _ _ I)|apply and_intro;[exact last|apply and_intro;[exact lo|apply and_intro;[exact depth|]]]].
   eapply left_equality;[apply symmetry;exact len|apply reflexive].
 - exact(record_bound _ (RoundRun.initial j v)e B0).
 - apply(Place.register _ e (Iteration.profile p) Zero(e 2)(RoundRun.initial j v)v(p 5)b q B0 (eq_reflexivity _ _)sel).
   + eapply transitive;[exact vb|apply ArithmeticAdditionCancellation.extend_right].
   + exact(l _ _ _ (r _ _ _ (r _ _ _ I))).
   + apply or_left;eapply transitivity;[exact len|]. apply symmetry;eapply transitivity;
     [apply ArithmeticSuccessorDeductions.left_successor|apply successor,ArithmeticAdditionOrder.left_zero].
   + exact B.
   + exact M.
   + exact E.
 - exact tape.
Qed.
Lemma params_at j f i:mapped(rn f)(params j)i=params(map_request(rn f)j)i.
Proof. intros;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];try reflexivity;
 unfold mapped,params;cbn [fields];rewrite record_ren;reflexivity. Qed.
Lemma result_at j p f:rename_formula f(Iteration.result(params j)p)=Iteration.result(params(map_request(rn f)j))(mapped(rn f)p).
Proof. rewrite Iteration.result_ren;unfold Iteration.result,Iteration.limit,tape_limit;rewrite !params_at.
 generalize (Iteration.final_code);intro A;unfold locals;f_equal;apply call_ext;intro j0.
 exact(f_equal _ (params_at j f j0)). Qed.
Theorem previously_funded (hold:Actions.preserve_positive)(lower:Actions.lower_peak)
 G W R0 check c t l0 h M0 radix T start v pre pv w R s labels (p b:env) q
 (F:derives G(RankWindow.input W R0 check c t l0 h M0 radix T start v))
 (D:derives G(digit T radix pre pv))(before:derives G(Le pre(RoundSource.start_position start l0)))
 (width:derives G(Le w pv))(cw:derives G(Le c w))(raw:derives G(RawViews.old w R))
 (scs:derives G(RawViews.sc w R(p 0)s))(scl:derives G(RawViews.sc w R(p 0)labels))
 (B:Bank.small G b pv)(bm:derives G(Bank.models b))(E:derives G(Bank.evidence p b q s labels c))(head:derives G(Eq c(p 5))):
 derives G(Iteration.result(params(RoundSource.scheduled(Succ c)Zero w R(p 0)s labels h M0 radix T start l0))p).
Proof.
 pose(j:=RoundSource.scheduled(Succ c)Zero w R(p 0)s labels h M0 radix T start l0).
 pose(sg:=l _ _ _ (r _ _ _ (r _ _ _ F))).
 assert(degrees:derives G(Le(Add Zero(Succ c))(Succ w))) by
   (eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply ArithmeticSuccessorDeductions.successor_monotone,cw]).
 pose(tape:=RoundSource.from_previous _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F (reflexive _ _) D before width degrees raw scs scl).
 assert(last:derives G(Le(index(params j)(Succ c))h)).
 { eapply left_equality;[apply symmetry,RoundSource.final_position|exact(LiteralStages.fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ F (reflexive _ _))]. }
 pose(room:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ (RoundRun.base j) _)last).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ sg room);intros J f v0 m vb d.
 change(derives J(rename_formula f(Iteration.result(params j)p)));rewrite result_at.
 pose proof(m _ sg)as sg';rewrite ArithmeticTowerRowSyntax.segment_rename in sg'.
 pose proof(m _ D)as old;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in old.
 pose(grows:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ sg' (m _ before)(m _ room)old d).
 pose proof(m _ tape)as written;rewrite RoundRun.result_ren in written.
 apply(at_digit hold lower J(map_request(rn f)j)v0 (mapped(rn f)p)(mapped(rn f)b)(rn f q)).
 - apply and_intro;[exact sg'|apply and_intro;[exact d|apply and_intro;[exact(transitive _ _ _ _ (m _ width) grows)|apply and_intro]]].
   + pose proof(m _ last)as last';cbn [rename_formula] in last';rewrite index_ren in last';exact last'.
   + apply and_intro;[exact(m _ degrees)|apply and_intro;[pose proof(m _ raw)as rr;rewrite Allocation.old_ren in rr;exact rr|apply and_intro]].
     * pose proof(m _ scs)as a;rewrite RawViews.sc_ren in a;exact a.
     * pose proof(m _ scl)as a;rewrite RawViews.sc_ren in a;exact a.
 - intros k hk;exact(transitive _ _ _ _ (m _ (B k hk))grows).
 - rewrite <-Actions.models_ren;exact(m _ bm).
 - pose proof(m _ (Actions.shift_peak _ _ _ _ _ _ _ _ head E))as a;rewrite Actions.evidence_ren in a;exact a.
 - apply successor;exact(m _ head).
 - apply eq_reflexivity.
 - apply eq_reflexivity.
 - exact written.
Qed.
Print Assumptions previously_funded.

