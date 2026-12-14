From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFactTransport ArithmeticOrderDifference ArithmeticFormulaActions.
From ManuscriptArithmeticPass Require RawViews Workspace DegreeProgram.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From ManuscriptRoundPropagation Require Export Place.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Opaque Resources.service Resources.store.

Definition degree (o:option term):=match o with None=>Zero|Some k=>Succ k end.
Definition next (o:option term):=match o with None=>Zero|Some k=>k end.
Lemma degree_ren o f:rn f(degree o)=degree(option_map(rn f)o).
Proof. destruct o;reflexivity. Qed.
Local Notation l:=and_left. Local Notation r:=and_right.
Definition compute (preserve:Actions.preserve_positive)(lower:Actions.lower_peak)
 G e p i x y a u R t o (C:Site.context G e p i x y a u)(D:derives G(Eq(a 12)(degree o)))
 (M:derives G(Receiver.installed(u 6)R t)):
 derives G(Actions.consequence p(Room.records(u 6)R t)(a 8)(a 9)(next o)).
Proof.
 pose(b:=Room.records(u 6)R t). pose(A:=Site.named _ _ _ _ _ _ _ _ _ C D).
 pose(B:=Site.old_fits _ _ _ _ _ _ _ _ C). pose(raw:=Room.raw_fund _ _ _ (Site.covered _ _ _ _ _ _ _ _ C)).
 assert(ev:derives G(Bank.evidence p b(u 8)(a 2)(a 3)(degree o))).
 { eapply(Bank.move _ _ (offset 9 u) b _ _ _ _ (Site.old_models _ _ _ _ _ _ _ _ C)(l _ _ _ M)).
   - eapply transitive;[exact(l _ _ _ B)|apply(ArithmeticTermTowerBounds.increasing 1280)].
   - eapply transitive;[exact(l _ _ _ (r _ _ _ B))|apply(ArithmeticTermTowerBounds.increasing 1536)].
   - eapply transitive;[exact(l _ _ _ (r _ _ _ (r _ _ _ B)))|apply(ArithmeticTermTowerBounds.increasing 1792)].
   - eapply transitive;[exact(r _ _ _ (r _ _ _ (r _ _ _ B)))|apply(ArithmeticTermTowerBounds.increasing 1792)].
   - exact(Actions.shift_peak _ _ _ _ _ _ _ _ D (Site.old_rows _ _ _ _ _ _ _ _ C)). }
 pose(table:=r _ _ _ M).
 pose(row:=Bank.move_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw
  (transitive _ _ _ _ (Resources.pass_room G(a 0)) raw)
  (l _ _ _ (l _ _ _ A))(l _ _ _ (l _ _ _ M))(r _ _ _ (l _ _ _ A))table(l _ _ _ (r _ _ _ A))).
 destruct o as [k|].
 - apply(Actions.positive preserve lower _ _ _ b (t 3)(u 8) k(a 2)(a 3) _ _ _ (Site.prior _ _ _ _ _ _ _ _ _ C D)).
   apply and_intro;[unfold Actions.fixed;repeat apply and_intro;apply eq_reflexivity|apply and_intro;[exact(l _ _ _ M)|apply and_intro;[exact table|]]].
   apply and_intro;[exact row|apply and_intro;[eapply left_equality;[exact D|exact(Site.cap_degree _ _ _ _ _ _ _ _ C)]|exact ev]].
 - pose(z:=ZeroDegree.count _ _ _ _ _ _ _ _ _ _ _ table (l _ _ _ (l _ _ _ M)) row (eq_reflexivity _ _)).
   pose(same:=ZeroPass.no_change _ _ _ _ _ _ _ _ _ _ _ table row z).
   pose(out:=Actions.wires _ _ _ _ _ _ _ _ _ (symmetry _ _ _ (l _ _ _ same))(symmetry _ _ _ (r _ _ _ same))ev).
   exact(and_intro _ _ _ (Actions.put _ _ _ _ _ _ (l _ _ _ out))(r _ _ _ out)).
Qed.
Definition at_receiver (preserve:Actions.preserve_positive)(lower:Actions.lower_peak)
 G e p i x y a u v R t o (C:Site.context G e p i x y a u)(D:derives G(Eq(a 12)(degree o)))
 (S:derives G(selected e(Succ i)v))(V:derives G(Le v(e 10)))(M:derives G(Receiver.installed(u 6)R t))
 (small:Bank.small G(Room.records(u 6)R t)(ArithmeticTermTowerBounds.iterate 2048(u 6))):
 derives G(packet e p(Succ i)y).
Proof.
 pose(f:=Site.initial C). pose(old:=Site.sample _ _ _ _ _ _ _ _ C).
 pose(cost:=Room.complete _ _ _ _ _ (l _ _ _ f)(l _ _ _ (r _ _ _ f))(Site.strict C) old S).
 pose(phys:=Site.physical C). pose(cover:=Site.covered _ _ _ _ _ _ _ _ C).
 pose(space:=RoundSlot.budgets _ _ _ _ _ _ (l _ _ _ f)(l _ _ _ (r _ _ _ f))(Site.strict C)old S cover).
 apply(Place.finish _ _ _ _ _ (offset 6 a)v(next o)(Room.records(u 6)R t)).
 - constructor.
   + intros j hj;apply(Site.bounds C (6+j));lia.
   + exact(l _ _ _ (r _ _ _ phys)).
   + exact S.
   + eapply transitive;[exact V|apply ArithmeticAdditionCancellation.extend_right].
   + eapply left_equality;[apply symmetry;exact(l _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ phys))))|exact(l _ _ _ space)].
   + intros j hj;exact(transitive _ _ _ _ (small j hj)cost).
   + exact(l _ _ _ M).
 - destruct o;[exact(after_positive _ _ _ _ _ (Site.balance _ _ _ _ _ _ _ _ C) D)|exact(after_zero _ _ _ _ (Site.balance _ _ _ _ _ _ _ _ C) D)].
 - exact(compute preserve lower _ _ _ _ _ _ _ _ _ _ _ C D M).
Qed.
Definition sampled (preserve:Actions.preserve_positive)(lower:Actions.lower_peak)
 G e p i x y a u v o (C:Site.context G e p i x y a u)(D:derives G(Eq(a 12)(degree o)))
 (S:derives G(selected e(Succ i)v))(V:derives G(Le v(e 10))):derives G(packet e p(Succ i)y).
Proof.
 apply(Receiver.with_bank _ (u 6));intros J f m R t M B;rewrite packet_ren.
 pose proof(m _ D)as d;cbn [rename_formula] in d;rewrite degree_ren in d.
 pose proof(m _ S)as s;rewrite selected_ren in s.
 exact(at_receiver preserve lower _ _ _ _ _ _ _ _ _ _ _ _(Site.lift _ _ _ _ _ _ _ _ _ _ m C)d s (m _ V) M B).
Qed.
Definition choose (preserve:Actions.preserve_positive)(lower:Actions.lower_peak)
 G e p i x y a u o (C:Site.context G e p i x y a u)(D:derives G(Eq(a 12)(degree o))):
 derives G(packet e p(Succ i)y).
Proof.
 pose(F:=Site.initial C);pose(last:=l _ _ _ (r _ _ _ F)).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ (l _ _ _ F)
 (transitive _ _ _ _ (index_mono _ _ _ _ (Site.strict C))last));intros J f v m vb S;rewrite packet_ren.
 pose proof(m _ D)as d;cbn [rename_formula] in d;rewrite degree_ren in d.
 rewrite index_ren in S.
 exact(sampled preserve lower _ _ _ _ _ _ _ _ v _(Site.lift _ _ _ _ _ _ _ _ _ _ m C)d S vb).
Qed.
Definition under_site G e p i x y a u A (C:Site.context G e p i x y a u):Site.context(A::G)e p i x y a u.
Proof. destruct C;constructor;try (apply under;assumption);intros;apply under;auto. Defined.
Theorem advance (preserve:Actions.preserve_positive)(lower:Actions.lower_peak)
 G e p i x y a u (C:Site.context G e p i x y a u):derives G(packet e p(Succ i)y).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete _ Zero (a 12)(zero _ _))| |].
 - eapply(choose preserve lower _ _ _ _ _ _ _ _ None (under_site _ _ _ _ _ _ _ _ _ C));apply symmetry,here.
 - pose(C0:=under_site _ _ _ _ _ _ _ _ (Le(Succ Zero)(a 12)) C).
   eapply ex_elim;[exact(ArithmeticOrderDifference.total _ (Succ Zero)(a 12)(here _ _))|].
   unfold shift_formula;rewrite packet_ren.
   match goal with |-derives (?F::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder (Le(Succ Zero)(a 12)::G) F) end.
   eapply(choose preserve lower _ _ _ _ _ _ _ _ (Some(Var 0))(Site.lift _ _ _ _ _ _ _ _ _ _ m C0)).
   eapply transitivity;[eapply and_right,here|]. eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,ArithmeticAdditionOrder.left_zero].
Qed.
Theorem rule (preserve:Actions.preserve_positive)(lower:Actions.lower_peak):TapeFold.local_rule Site.frame Payload.code.
Proof.
 intros G e p i x y F I E P;rewrite Site.frame_exact in F;rewrite !Payload.exact_code in *.
 eapply(RoundRun.open_edge _ _ _ _ _ _ E);intros J f m a b A;rewrite packet_ren.
 pose proof(m _ P)as old;rewrite packet_ren in old. pose proof(m _ F)as fr;rewrite Site.setup_ren in fr.
 eapply(Payload.read _ _ _ _ _ _ old);intros K g n u U;rewrite packet_ren.
 pose proof(n _ A)as edge;rewrite Site.edge_ren in edge. pose proof(n _ fr)as fj;rewrite Site.setup_ren in fj.
 apply(advance preserve lower _ _ _ _ (rn g(rn f x)) _ (mapped(rn g)a)u);constructor;
 [exact fj|exact(n _ (m _ I))|exact edge|intros j hj;exact(n _ (b j hj))|exact U].
Qed.
Print Assumptions rule.

