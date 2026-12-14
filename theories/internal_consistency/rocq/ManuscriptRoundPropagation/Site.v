From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFactTransport ArithmeticOrderDifference ArithmeticFormulaActions.
From ManuscriptArithmeticPass Require RawViews Workspace DegreeProgram.
From ManuscriptFixedPass Require Resources Allocation.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From ManuscriptRoundPropagation Require Export Actions Receiver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Opaque Resources.service Resources.store Room.raw Room.six Room.marks Bank.models Bank.evidence.

Definition setup (e p:env):=And(valid e)(And(Le(index e(e 0))(e 9))
 (And(Eq(e 8)Zero)(And(Eq(e 5)(p 0))(Le(e 0)(Succ(p 5)))))).
Definition frame:=setup Var(tailvars 14).
Lemma frame_exact e p:global frame e p=setup e p.
Proof. unfold global,RoundLogic.call,frame,setup;cbn [subst_formula];rewrite valid_sub,index_sub;reflexivity. Qed.
Lemma setup_ren e p f:rename_formula f(setup e p)=setup(mapped(rn f)e)(mapped(rn f)p).
Proof. unfold setup;cbn [rename_formula];rewrite valid_ren,index_ren;reflexivity. Qed.
Lemma edge_ren e i x y a f:rename_formula f(edge_fields e i x y a)=edge_fields(mapped(rn f)e)(rn f i)(rn f x)(rn f y)(mapped(rn f)a).
Proof. unfold edge_fields,source;cbn [rename_formula];rewrite !record_ren,Allocation.old_ren,!RawViews.sc_ren,RoundTransition.actual_ren,(Resources.service_ren (a 0) f);reflexivity. Qed.
Record context G e p i x y a u:={
 initial:derives G(setup e p); strict:derives G(Le(Succ i)(e 0)); physical:derives G(edge_fields e i x y a);
 bounds:forall j,j<13->derives G(Le(a j)(pool e)); incoming:derives G(Payload.witness e p i x u)
}.
Arguments initial {_ _ _ _ _ _ _ _}. Arguments strict {_ _ _ _ _ _ _ _}. Arguments physical {_ _ _ _ _ _ _ _}.
Arguments bounds {_ _ _ _ _ _ _ _}. Arguments incoming {_ _ _ _ _ _ _ _}.
Definition lift G J f e p i x y a u (m:ArithmeticSourceModelWitnesses.extends G J f)(C:context G e p i x y a u):
 context J(mapped(rn f)e)(mapped(rn f)p)(rn f i)(rn f x)(rn f y)(mapped(rn f)a)(mapped(rn f)u).
Proof.
 constructor;[rewrite <-setup_ren;exact(m _ (initial C))|exact(m _ (strict C))|rewrite <-edge_ren;exact(m _ (physical C))|
 intros;exact(m _ (bounds C _ H))|rewrite <-Payload.witness_ren;exact(m _ (incoming C))].
Defined.
Local Notation l:=and_left. Local Notation r:=and_right.
Definition balance G e p i x y a u (C:context G e p i x y a u):derives G(Eq(e 0)(Add(Succ i)(a 12))):=l _ _ _ (r _ _ _ (r _ _ _ (physical C))).
Definition sample G e p i x y a u (C:context G e p i x y a u):derives G(selected e i(u 6)):=l _ _ _ (r _ _ _ (incoming C)).
Definition same G e p i x y a u (C:context G e p i x y a u) j (B:j<6):derives G(Eq(u j)(a j)).
Proof. apply RoundReadback.component;[exact B|eapply transitivity;[apply symmetry;exact(l _ _ _ (incoming C))|exact(l _ _ _ (physical C))]]. Qed.
Definition covered G e p i x y a u (C:context G e p i x y a u):derives G(Le(a 0)(u 6)).
Proof. eapply left_equality;[exact(same _ _ _ _ _ _ _ _ C 0 ltac:(lia))|exact(l _ _ _ (r _ _ _ (r _ _ _ (incoming C))))]. Qed.
Definition cap_degree G e p i x y a u (C:context G e p i x y a u):derives G(Le(a 12)(p 5)).
Proof. pose(h:=r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (initial C))))).
 apply ArithmeticDiscreteOrder.reflects;eapply transitive;[|exact h].
 eapply right_equality;[apply symmetry;exact(balance _ _ _ _ _ _ _ _ C)|].
 eapply right_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left. Qed.
Definition old_models G e p i x y a u (C:context G e p i x y a u):derives G(Bank.models(offset 9 u)):=
 l _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (incoming C)))))).
Definition old_fits G e p i x y a u (C:context G e p i x y a u):derives G(fits(offset 9 u)(u 6)):=
 l _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (incoming C))))).
Definition old_rows G e p i x y a u (C:context G e p i x y a u):derives G(Bank.evidence p(offset 9 u)(u 8)(a 2)(a 3)(a 12)).
Proof.
 pose(h:=r _ _ _ (r _ _ _ (r _ _ _ (incoming C)))).
 eapply Actions.wires;[exact(same _ _ _ _ _ _ _ _ C 2 ltac:(lia))|exact(same _ _ _ _ _ _ _ _ C 3 ltac:(lia))|].
 eapply Actions.shift_peak;[exact(current_peak _ _ _ _ _ (l _ _ _ h)(strict C)(balance _ _ _ _ _ _ _ _ C))|exact(r _ _ _ (r _ _ _ (r _ _ _ h)))].
Qed.
Lemma change_depth G w R n n' s (N:derives G(Eq n n'))(S:derives G(RawViews.sc w R n s)):derives G(RawViews.sc w R n' s).
Proof. eapply(ArithmeticFactTransport.transport _ _ _ _ [n;s]);[repeat split;first[exact N|apply eq_reflexivity|exact tt]|exact S]. Qed.
Definition named G e p i x y a u d (C:context G e p i x y a u)(D:derives G(Eq(a 12)d)):
 derives G(RoundTransition.actual(a 0)(p 0)d(a 2)(a 3)(a 7)(a 10)(a 8)(a 9)(a 11)).
Proof.
 pose(h:=r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (physical C)))))).
 pose(f:=r _ _ _ (r _ _ _ (initial C))). pose(n:=l _ _ _ (r _ _ _ f)).
 apply and_intro;[exact(l _ _ _ h)|apply and_intro].
 - eapply Actions.degree;[|exact(l _ _ _ (r _ _ _ h))].
   eapply transitivity;[apply addition_left;exact(l _ _ _ f)|].
   eapply transitivity;[apply ArithmeticAdditionOrder.left_zero|exact D].
 - pose(t:=r _ _ _ (r _ _ _ h)). apply and_intro;[eapply change_depth;[exact n|exact(l _ _ _ t)]|apply and_intro;[eapply change_depth;[exact n|exact(l _ _ _ (r _ _ _ t))]|exact(r _ _ _ (r _ _ _ t))]].
Qed.
Definition prior G e p i x y a u k (C:context G e p i x y a u)(D:derives G(Eq(a 12)(Succ k))):
 Actions.prior G p(u 6)(u 8)k(a 2)(a 3)(a 8)(a 9)(a 11).
Proof.
 pose(h:=l _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (physical C)))))).
 pose(n:=l _ _ _ (r _ _ _ (r _ _ _ (r _ _ _ (initial C))))).
 refine(Actions.Build_prior _ _ _ _ _ _ _ _ _ _ (offset 9 u)(old_models _ _ _ _ _ _ _ _ C)(old_fits _ _ _ _ _ _ _ _ C) _
  (a 0)(a 1)(a 7)(a 10)(covered _ _ _ _ _ _ _ _ C)(l _ _ _ h) _ _ (named _ _ _ _ _ _ _ _ _ C D)).
 - exact(Actions.shift_peak _ _ _ _ _ _ _ _ D (old_rows _ _ _ _ _ _ _ _ C)).
 - exact(change_depth _ _ _ _ _ _ n (l _ _ _ (r _ _ _ h))).
 - exact(change_depth _ _ _ _ _ _ n (r _ _ _ (r _ _ _ h))).
Defined.

