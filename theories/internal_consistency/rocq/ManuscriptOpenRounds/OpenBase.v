From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFactTransport ArithmeticOrderDifference ArithmeticFormulaActions.
From ManuscriptArithmeticPass Require RawViews Workspace DegreeProgram.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerRowSyntax ArithmeticTowerSyntax
 ArithmeticAdditionAssociativity ArithmeticWorkerBodyEnvironment ArithmeticModelCarrier ArithmeticBinaryConstructors.
From ManuscriptPassSize Require RankWindow SourceSlots StageBudget.
From ManuscriptSeedEntry Require OpenState Slot.
From ManuscriptOpenRounds Require Export OpenRun.
From ManuscriptRoundPropagation Require Import EntryRun.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Opaque Resources.service Resources.store Room.raw Room.six Room.marks Bank.models Bank.evidence.

Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition end_index (e:env):=Add(e 8)(Mul RoundSlot.rate(Succ(e 0))).
Definition segment (e:env):=ArithmeticTowerSyntax.segment(e 4)(e 5)(e 6)(e 7).
Definition sample (e:env)i v:=digit(e 7)(e 6)i v.
Definition input_state (e a:env) q:=OpenState.state a q(e 2)(e 3)(e 0).
Lemma state_ren e a q f:rename_formula f(input_state e a q)=input_state(mapped(rn f)e)(mapped(rn f)a)(rn f q).
Proof. unfold input_state,OpenState.state;cbn [rename_formula];rewrite Actions.models_ren,Actions.evidence_ren,!fact_rename;reflexivity. Qed.
Lemma end_ren e f:rn f(end_index e)=end_index(mapped(rn f)e).
Proof. reflexivity. Qed.
Definition from_digit G e a v0 q R (hold:Actions.preserve_positive)(lower:Actions.lower_peak)
 (sg:derives G(segment e))(last:derives G(Le(end_index e)(e 4)))(d:derives G(sample e(e 8)v0))
 (fund:derives G(Le(e 1)v0))(raw:derives G(RawViews.old(e 1)R))
 (B:Bank.small G a(e 1))(S:derives G(input_state e a q)):derives G(OpenRun.round e R).
Proof.
 pose(j:=OpenRun.request e R);pose(p:=OpenState.params(e 0));pose(bm:=l _ _ _ S).
 pose(data:=r _ _ _ S);pose(rows:=l _ _ _ data);pose(sc:=r _ _ _ data).
 pose(cw:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 (r _ _ _ rows))(B 6 ltac:(lia))).
 assert(I:derives G(RoundRun.input j v0)).
 { apply and_intro;[exact sg|apply and_intro;[exact d|apply and_intro;[exact fund|apply and_intro;[exact last|apply and_intro]]]].
   - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply ArithmeticSuccessorDeductions.successor_monotone,cw].
   - apply and_intro;[exact raw|apply and_intro].
     + exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (B 0 ltac:(lia))(l _ _ _ bm)raw(l _ _ _ sc)).
     + exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (B 0 ltac:(lia))(l _ _ _ bm)raw(r _ _ _ sc)). }
 apply(EntryRun.at_digit hold lower _ j v0 p a q I);[intros i hi;exact(transitive _ _ _ _ (B i hi)fund)|exact bm|exact rows|
 apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(RoundRun.construct G j v0 I)].
Qed.
Theorem at_bank (hold:Actions.preserve_positive)(lower:Actions.lower_peak) G e pre a q
 (sg:derives G(segment e))(last:derives G(Le(end_index e)(e 4)))(old:derives G(sample e pre(e 1)))
 (before:derives G(Le pre(e 8)))(B:Bank.small G a(e 1))(S:derives G(input_state e a q)):derives G(OpenRun.result e).
Proof.
 pose(room:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ (e 8) _)last).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ sg room);intros J f v0 m vb d;rewrite OpenRun.result_ren.
 pose proof(m _ sg)as sg';unfold segment in sg';rewrite ArithmeticTowerRowSyntax.segment_rename in sg'.
 pose proof(m _ old)as o;unfold sample in o;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in o.
 pose(fund:=ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ sg'(m _ before)(m _ room)o d).
 pose proof(m _ S)as state;rewrite state_ren in state.
 eapply(Supply.open_one Supply.raw J (rn f(e 1))Zero Zero);intros K g n R bound raw;rewrite OpenRun.result_ren.
 pose(e':=mapped(rn g)(mapped(rn f)e)).
 apply(OpenRun.store K e' R bound);apply(from_digit K e' (mapped(rn g)(mapped(rn f)a))(rn g v0)(rn g(rn f q))R hold lower).
 - pose proof(n _ sg')as s;rewrite ArithmeticTowerRowSyntax.segment_rename in s;exact s.
 - exact(n _ (m _ last)).
 - pose proof(n _ d)as k;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in k;exact k.
 - exact(n _ fund).
 - exact raw.
 - intros i hi;exact(n _ (m _ (B i hi))).
 - pose proof(n _ state)as s;rewrite state_ren in s;exact s.
Qed.
Lemma inputs_at c pv s h ht M b T first f j:mapped(rn f)(OpenRun.inputs c pv s h ht M b T first)j=
 OpenRun.inputs(rn f c)(rn f pv)(rn f s)(rn f h)(rn f ht)(rn f M)(rn f b)(rn f T)(rn f first)j.
Proof. destruct j as [|[|[|[|[|[|[|[|[|j]]]]]]]]];try reflexivity;apply OpenState.term_ren. Qed.
Theorem from_open (hold:Actions.preserve_positive)(lower:Actions.lower_peak) G c ht M b T first pre pv cert s h
 (sg:derives G(ArithmeticTowerSyntax.segment ht M b T))(last:derives G(Le(Add first(Mul RoundSlot.rate(Succ c)))ht))
 (old:derives G(digit T b pre pv))(before:derives G(Le pre first))(P:derives G(OpenState.packet pv cert s h c)):
 derives G(OpenRun.result(OpenRun.inputs c pv s h ht M b T first)).
Proof.
 eapply(OpenState.use _ _ _ _ _ _ _ P);intros J f m a B E;rewrite OpenRun.result_ren,(OpenRun.result_ext _ _ (inputs_at c pv s h ht M b T first f)).
 pose proof(m _ sg)as t;rewrite ArithmeticTowerRowSyntax.segment_rename in t.
 pose proof(m _ old)as d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in d.
 eapply(at_bank hold lower _ _ (rn f pre)a _ t (m _ last) d (m _ before)B E).
Qed.
Definition adjusted start len nodes:=Add(SourceSlots.source start len nodes)RoundSlot.rate.
Lemma last_at G start len nodes c:
 derives G(Eq(Add(adjusted start len nodes)(Mul RoundSlot.rate(Succ c)))(SourceSlots.end_position start len nodes(Succ c))).
Proof. eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 apply addition_right;eapply transitivity;[apply ArithmeticAdditionOrder.commutative|apply symmetry,arithmetic,multiplication_successor].
Qed.
Theorem after_source (hold:Actions.preserve_positive)(lower:Actions.lower_peak)
 G W R0 check c t len ht M b T start v nodes pre pv cert s h
 (F:derives G(RankWindow.input W R0 check c t len ht M b T start v))(nodes_fit:derives G(Le nodes(Succ c)))
 (old:derives G(digit T b pre pv))(before:derives G(Le pre(adjusted start len nodes)))
 (P:derives G(OpenState.packet pv cert s h c)):derives G(OpenRun.result(OpenRun.inputs c pv s h ht M b T(adjusted start len nodes))).
Proof. eapply(from_open hold lower);[exact(l _ _ _ (r _ _ _ (r _ _ _ F)))| |exact old|exact before|exact P].
 eapply left_equality;[apply symmetry,last_at|exact(SourceSlots.fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F nodes_fit (reflexive _ _))].
Qed.
(** Use the very next 2048-position digit to pay the prepared open seed. *)
Theorem from_source_end (hold:Actions.preserve_positive)(lower:Actions.lower_peak)
 G W R0 check c t len ht M b T start v nodes z pv cert s h
 (F:derives G(RankWindow.input W R0 check c t len ht M b T start v))(nodes_fit:derives G(Le nodes(Succ c)))
 (old:derives G(digit T b(SourceSlots.source start len nodes)z))(new:derives G(digit T b(adjusted start len nodes)pv))
 (P:derives G(OpenState.packet(OpenState.budget z)cert s h c)):
 derives G(OpenRun.result(OpenRun.inputs c pv s h ht M b T(adjusted start len nodes))).
Proof. eapply(after_source hold lower);[exact F|exact nodes_fit|exact new|apply reflexive|].
 assert(fit:derives G(Le(adjusted start len nodes)ht)).
 { eapply transitive;[exact(ArithmeticAdditionCancellation.extend_right G(adjusted start len nodes)(Mul RoundSlot.rate(Succ c)))|].
   eapply left_equality;[apply symmetry,last_at|exact(SourceSlots.fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F nodes_fit(reflexive _ _))]. }
 exact(Slot.at_digit _ _ _ _ _ _ _ _ _ _ _ _ (l _ _ _ (r _ _ _ (r _ _ _ F))) fit old new P).
Qed.
Print Assumptions from_open.
Print Assumptions after_source.
Print Assumptions from_source_end.

