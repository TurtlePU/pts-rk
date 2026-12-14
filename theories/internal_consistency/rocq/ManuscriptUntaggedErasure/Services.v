(** Fixed-width source fields, numeric service, both raw shifts and Code clause installation. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticPass Require Import Workspace RawViews.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From ManuscriptUntaggedErasure Require Export Window.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptSourceCoherence Require Untagged.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalTotality ArithmeticNumericEnvelopes ArithmeticPolynomialShift ArithmeticPolynomialShiftSyntax
 ArithmeticPairSquaring ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticNumericFiniteModel ArithmeticModelCarrier ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticCallSyntax ArithmeticDomainSyntax ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition A(e:env):=base(e 1)(e 3).
Definition B(e:env):=middle(e 1)(e 3).
Lemma promote G e t (b:derives G(Le t(A e))):derives G(Le t(B e)).
Proof. eapply transitive;[exact b|apply(ArithmeticTermTowerBounds.increasing 256)]. Qed.
Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Definition source_raw G e(M:derives G(models e)):=l _ _ _ M.
Definition tags G e(M:derives G(models e)):=l _ _ _(r _ _ _ M).
Definition raw G e(M:derives G(models e)):=l _ _ _(r _ _ _(r _ _ _ M)).
Definition six G e(M:derives G(models e)):=l _ _ _(r _ _ _(r _ _ _(r _ _ _ M))).
Definition limits G e(M:derives G(models e)):=r _ _ _(r _ _ _(r _ _ _(r _ _ _(r _ _ _(r _ _ _ M))))).
Definition raw_room G e(M:derives G(models e)):=l _ _ _(limits _ _ M).
Definition six_room G e(M:derives G(models e)):=r _ _ _(limits _ _ M).

Lemma copy G e op xs (M:derives G(models e))(row:derives G(fact(e 2)(Succ(e 1))op xs)):
 derives G(fact(e 6)(Succ(e 5))op xs).
Proof. apply(ArithmeticModelCarrier.original_fact G(e 1)(e 5)(e 2)(e 6) op xs);[|exact(source_raw _ _ M)|exact(raw _ _ M)|exact row].
 eapply transitive;[|exact(raw_room _ _ M)]. eapply transitive;[apply(promote _ e),raw_bound|exact(ArithmeticTermTowerBounds.increasing 256 G(B e))]. Qed.
Lemma original_field G e op xs i (row:derives G(fact(e 2)(Succ(e 1))op xs)):derives G(Le(nth i xs Zero)(A e)).
Proof. eapply transitive;[exact(Payment.within _ _ _ _ _ i row)|apply raw_bound]. Qed.
Lemma tag_field G e x v (row:derives G(Untagged.row(e 3)(e 4)x v)):derives G(Le v(A e)).
Proof. eapply transitive;[exact(Payment.within _ _ _ _ _ 1 row)|apply tags_bound]. Qed.
Lemma value G e n x v w (scoped:derives G(sc(e 1)(e 2)n x))(output:derives G(ready e n x v w)):
 derives G(Le w(A e)).
Proof. exact(paid_bound _ _ _ _ _ (Payment.within _ _ _ _ _ 1 scoped)(and_right _ _ _(and_right _ _ _ output))). Qed.
Lemma A_ren e f:rn f(A e)=A(act f e).
Proof. unfold A,base,Storage.exponent;cbn [rename_term];rewrite ArithmeticNaturalTotality.ambient_rename;reflexivity. Qed.
Lemma B_ren e f:rn f(B e)=B(act f e).
Proof. unfold B,middle,Workspace.price. rewrite ArithmeticTermTowerBounds.iterate_rename;apply f_equal,A_ren. Qed.
Lemma literal3 G e:derives G(Le(nc 3)(B e)).
Proof. exact(Workspace.pay G(nc 3)(fun _=>Zero)(A e) ltac:(vm_compute;lia)(fun _=>zero _ _)). Qed.
Lemma dummy_price G e:derives G(Le dummy(B e)).
Proof. exact(Workspace.pay G dummy(fun _=>Zero)(A e) ltac:(vm_compute;lia)(fun _=>zero _ _)). Qed.
Lemma numeric G e i Z (M:derives G(models e))(I:derives G(Le i(A e)))
 (go:forall J f,mv G J f->forall hi,
 derives J(ArithmeticPairEnvelope.envelope(ArithmeticNumericEnvelopes.ambient(plus3(rn f i)))hi)->
 derives J(fact(rn f(e 6))(Succ(rn f(e 5))) Natural[hi;plus3(rn f i)])->
 derives J(Le hi(B(act f e)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(p:=fun _ :nat=>i).
 pose(room:=Workspace.pay G(ArithmeticNumericEnvelopes.head_limit(plus3(Var 0)))p(A e) ltac:(vm_compute;lia)(fun _=>I)).
 assert(max:derives G(Le(ArithmeticNumericEnvelopes.head_limit(plus3 i))(e 5))).
 { eapply transitive;[exact room|exact(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(B e))(raw_room _ _ M))]. }
 eapply ex_elim;[exact(ArithmeticNaturalTotality.natural_total _ _ _ (plus3 i) (raw _ _ M)max)|].
 match goal with |-derives (?D::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G D);pose(H:=here J D)end.
 apply(go _ S m (Var 0)(and_left _ _ _ (and_right _ _ _ H))(and_right _ _ _ (and_right _ _ _ H))).
 eapply transitive;[exact(and_left _ _ _ H)|].
 exact(Workspace.pay _ (Exp(ArithmeticNumericEnvelopes.ambient(plus3(Var 0)))) (fun _=>rn S i)(A(act S e)) ltac:(vm_compute;lia)
  (fun _=>ltac:(pose proof(m _ I)as v;cbn [rename_formula]in v;rewrite A_ren in v;exact v))).
Qed.
Lemma shift G e n t Z (M:derives G(models e))(N:derives G(Le n(B e)))(T:derives G(Le t(B e)))
 (scoped:derives G(sc(e 5)(e 6)n t))
 (go:forall J f,mv G J f->forall u,derives J(Le u(ArithmeticPairSquaring.square(rn f t)))->
 derives J(fact(rn f(e 6))(Succ(rn f(e 5)))Shift[Zero;rn f t;u])->
 derives J(sc(rn f(e 5))(rn f(e 6))(Succ(rn f n))u)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(p:=fun i=>nth i[n;t]Zero).
 assert(S:Workspace.small G p(B e))by(unfold p;intros [|[|i]];[exact N|exact T|destruct i;apply zero]).
 pose(pay:=Workspace.pay G (ArithmeticPolynomialShiftSyntax.capacity(Var 0)(Var 1))p(B e)ltac:(vm_compute;lia)S).
 assert(h:derives G(Le(ArithmeticPolynomialShiftSyntax.capacity n t)(e 5))).
 { eapply transitive;[exact pay|exact(raw_room _ _ M)]. }
 eapply ex_elim;[exact(ArithmeticPolynomialShift.construct _ _ _ _ _ n Zero t (raw _ _ M)(raw _ _ M) h (zero _ _)scoped)|].
 match goal with |- derives (?D::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G D);pose(d:=here J D)end.
 exact(go _ Datatypes.S m (Var 0)(and_left _ _ _ d)(and_left _ _ _ (and_right _ _ _ d))(and_right _ _ _ (and_right _ _ _ d))).
Qed.
Definition erasure_rules:=[erase_sort;erase_var;erase_pi;erase_lam;erase_app].
Definition full k a:=nth 1(snd(head_row k a))Zero.
Definition erased k a:=nth 2(snd(head_row k a))Zero.
Lemma install G e k a (is_erasure:In k erasure_rules)(M:derives G(models e))(b:Workspace.small G a(B e))
 (C:derives G(EquationRows.rows(e 8)(Succ(e 7))(recursive_rows k a)))
 (O:derives G(EquationRows.rows(e 6)(Succ(e 5))(original k a)))(guard:derives G(TypingRows.condition k a))
 (full_bound:derives G(Le(full k a)(B e)))(erased_bound:derives G(Le(erased k a)(B e))):
 derives G(fact(e 8)(Succ(e 7))(fst(head_row k a))(snd(head_row k a))).
Proof.
 eapply TypingRows.install;[exact(six _ _ M)|intros i hi;exact(transitive _ _ _ _ (b i)
   (transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(B e))(six_room _ _ M)))|exact C|exact O|exact guard|].
 pose(v:=fun i=>nth i[a 0;full k a;erased k a]Zero).
 assert(small:Workspace.small G v(B e))by(unfold v;intros [|[|[|j]]];[exact(b 0)|exact full_bound|exact erased_bound|destruct j;apply zero]).
 pose proof(Workspace.pay G(invoke Code[Var 0;Var 1;Var 2])v(B e)ltac:(vm_compute;lia)small)as pay;rewrite ArithmeticCallSyntax.invoke_subst in pay.
 eapply transitive;[|exact(six_room _ _ M)].
 change(derives G(Le(invoke Code[a 0;full k a;erased k a])(Workspace.price(B e)))) in pay.
 destruct k;cbn [erasure_rules In] in is_erasure;try solve[exfalso;intuition discriminate];exact pay.
Qed.
