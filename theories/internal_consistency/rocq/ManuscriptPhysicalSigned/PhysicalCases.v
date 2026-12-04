(** Each case reads the actual child proof. The contractum and the
    unrecorded transitivity midpoint retain their literal numbers. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions ArithmeticTreeCodes ArithmeticClauseInvariant ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticTermTowerBounds ArithmeticDigitBounds ArithmeticAdditionCancellation.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From ManuscriptObservationCost Require Payment.
From ManuscriptSignedSubstitution Require Import Fold Window.
From ManuscriptPhysicalSigned Require Export Rows.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition cost e (q:opcode*list term):=goal e(kind q)(nth 0(snd q)Zero)(nth 1(snd q)Zero)(nth 2(snd q)Zero)(nth 3(snd q)Zero).
Definition branch i:=forall G e a,derives G(Rows.setup e)->TypingViews.premises G(e 3)(Succ(e 2))(EquationProgram.syntax i a)->
 (forall j q,nth_error(EquationProgram.child i a)j=Some q->derives G(cost e q))->
 derives G(Le(Add(a 0)(nth 1 (EquationProgram.fields i a) Zero))(e 4))->
 derives G(ready e(kind(output i a))(a 0)(nth 1 (EquationProgram.fields i a) Zero)(nth 2 (EquationProgram.fields i a) Zero)(nth 3 (EquationProgram.fields i a) Zero)).
Lemma below G x d B (small:derives G(Le(Succ x)d))(bound:derives G(Le d B)):derives G(Le x B).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,small|exact bound]. Qed.
Ltac price_regs F:=
 intros [|[|[|[|[|[|j]]]]]] ord;cbn[EquationRows.arity]in ord;try lia;
 first[assumption|eapply into_regs;[exact F|eassumption]|
 eapply transitive;[eassumption|apply ArithmeticTermTowerBounds.increasing]].
Ltac unpack ih H px py:=pose proof(and_left _ _ _ ih)as H;pose proof(and_left _ _ _(and_right _ _ _ ih))as px;
 pose proof(and_right _ _ _(and_right _ _ _ ih))as py.
Ltac raw_rows:=cbn[EquationProgram.syntax EquationProgram.child EquationRows.rows ArithmeticClauseInvariant.formulas map fst snd];
 repeat first[apply eq_reflexivity|assumption|apply and_intro].
Theorem contract:branch EquationProgram.contract.
Proof. intros G e a F external kids fund;pose(N:=level _ _ _ _ fund);pose(D:=part _ _ _ _ fund).
 pose(code:=pair_term(a 1)(pair_term(a 2)(a 3))).
 pose(inner:=below _ _ _ _ (ArithmeticPairDeductions.right_bound G _ code)D).
 pose(A:=below _ _ _ _ (ArithmeticPairDeductions.left_bound G _ _)inner).
 pose(bu:=below _ _ _ _ (ArithmeticPairDeductions.right_bound G _ _)inner).
 pose(B:=below _ _ _ _ (ArithmeticPairDeductions.left_bound G _ _)bu).
 pose(U:=below _ _ _ _ (ArithmeticPairDeductions.right_bound G _ _)bu).
 pose(scoped:=fun n t=>scope G(e 2)(e 3)(e 5)(e 4)(e 8)n t(old _ _ F)(dst _ _ F)(path _ _ F)).
 pose(sa:=scoped _ _ (external 0 _ _ eq_refl)N A).
 assert(next:derives G(Le(Succ(a 0))(e 4))).
 { eapply level;exact(descend _ _ _ _ _ fund(ArithmeticPairDeductions.right_bound G _ code)). }
 pose(sb:=scoped _ _ (external 1 _ _ eq_refl)next B).
 pose(su:=scoped _ _ (external 2 _ _ eq_refl)N U).
 pose(c:=cut _ _ _ _ _ _ _ _ _ _ (old _ _ F)(dst _ _ F)(path _ _ F)(external 1 _ _ eq_refl)(external 2 _ _ eq_refl)(external 3 _ _ eq_refl)N B U).
 pose(y:=Payment.within _ _ _ _ _ 3 c).
 eapply(Rows.install _ _ EquationProgram.contract a F fund).
 - eapply redex;[|exact(into_raw _ _ _ F A)|exact(into_raw _ _ _ F B)|exact(into_raw _ _ _ F U)].
   eapply transitive;[|exact(ArithmeticPairDeductions.right_bound G _ code)].
   apply ArithmeticSuccessorDeductions.successor_monotone;eapply transitive;[|apply ArithmeticPairDeductions.left_bound];apply ArithmeticSuccessorDeductions.successor_monotone,zero.
 - apply field;exact y.
 - price_regs F.
 - apply eq_reflexivity.
 - raw_rows.
Qed.
Theorem refl:branch EquationProgram.refl.
Proof. intros G e a F ext kids fund;pose(N:=level _ _ _ _ fund);pose(t:=below _ _ _ _ (ArithmeticPairDeductions.right_bound G _ _)(part _ _ _ _ fund)).
 pose(s:=scope _ _ _ _ _ _ _ _ (old _ _ F)(dst _ _ F)(path _ _ F)(ext 0 _ _ eq_refl)N t).
 eapply(Rows.install _ _ EquationProgram.refl a F fund);[apply Envelope.field;exact(into_raw _ _ _ F t)|apply Envelope.field;exact(into_raw _ _ _ F t)|price_regs F|apply eq_reflexivity|raw_rows].
Qed.
Lemma binary_left G k x y:derives G(Le(Succ x)(binary k x y)).
Proof. apply ArithmeticBinaryConstructors.first_bound. Qed.
Lemma binary_right G k x y:derives G(Le(Succ y)(binary k x y)).
Proof. apply ArithmeticBinaryConstructors.second_bound. Qed.
Lemma inner_room G p n d key B(H:derives G(Le(Add n d)B))(l:derives G(Le(Succ key)d)):
 derives G(Le(Add(EquationProgram.inside p n)key)B).
Proof. destruct p;first[apply descend with(d:=d);assumption|apply stay with(d:=d);assumption]. Qed.
Theorem left p:branch(EquationProgram.left p).
Proof. intros G e a F ext kids fund;pose(N:=level _ _ _ _ fund);pose(D:=part _ _ _ _ fund).
 pose(gap:=binary_left G(EquationProgram.left_tag p)(a 1)(a 4)).
 pose(frozen:=binary_right G(EquationProgram.left_tag p)(a 1)(a 4)).
 pose(key:=below _ _ _ _ gap D);pose(t:=below _ _ _ _ frozen D).
 pose(ih:=imp_elim _ _ _(kids 0 _ eq_refl)(stay _ _ _ _ _ fund gap));unpack ih H px py.
 pose(X:=registers _ _ _ _ (into_raw _ _ _ F key) px);pose(Y:=registers _ _ _ _ (into_raw _ _ _ F key) py).
 pose(arg:=field G(e 8)(a 4)(a 1)(into_raw _ _ _ F t)).
 pose(s:=scope _ _ _ _ _ _ _ _ (old _ _ F)(dst _ _ F)(path _ _ F)(ext 0 _ _ eq_refl)(level _ _ _ _ (inner_room _ p _ _ _ _ fund gap))t).
 eapply(Rows.install _ _ (EquationProgram.left p)a F fund).
 - eapply parent;[destruct p;cbn;lia|exact gap|exact px|exact arg].
 - eapply parent;[destruct p;cbn;lia|exact gap|exact py|exact arg].
 - price_regs F.
 - raw_rows.
 - raw_rows.
Qed.
Theorem right p:branch(EquationProgram.right p).
Proof. intros G e a F ext kids fund;pose(N:=level _ _ _ _ fund);pose(D:=part _ _ _ _ fund).
 pose(gap:=binary_right G(EquationProgram.right_tag p)(a 1)(a 2)).
 pose(frozen:=binary_left G(EquationProgram.right_tag p)(a 1)(a 2)).
 pose(key:=below _ _ _ _ gap D);pose(t:=below _ _ _ _ frozen D).
 pose(ih:=imp_elim _ _ _(kids 0 _ eq_refl)(inner_room _ p _ _ _ _ fund gap));unpack ih H px py.
 pose(X:=registers _ _ _ _ (into_raw _ _ _ F key) px);pose(Y:=registers _ _ _ _ (into_raw _ _ _ F key) py).
 pose(arg:=field G(e 8)(a 1)(a 2)(into_raw _ _ _ F t)).
 pose(s:=scope _ _ _ _ _ _ _ _ (old _ _ F)(dst _ _ F)(path _ _ F)(ext 0 _ _ eq_refl)N t).
 eapply(Rows.install _ _ (EquationProgram.right p)a F fund).
 - eapply parent;[destruct p;cbn;lia|exact gap|exact arg|exact px].
 - eapply parent;[destruct p;cbn;lia|exact gap|exact arg|exact py].
 - price_regs F.
 - raw_rows.
 - raw_rows.
Qed.
Local Ltac promote gap h:=eapply widen;[apply ArithmeticCallBounds.forget_successor;exact gap|exact h].
Theorem one (rev:bool):branch(if rev then EquationProgram.sym else EquationProgram.reduce).
Proof. destruct rev;intros G e a F ext kids fund;pose(N:=level _ _ _ _ fund);pose(D:=part _ _ _ _ fund);
 [pose(gap:=ArithmeticPairDeductions.right_bound G (atom ESym)(a 1))|pose(gap:=ArithmeticPairDeductions.right_bound G (atom EReduce)(a 1))];pose(key:=below _ _ _ _ gap D);
 pose(ih:=imp_elim _ _ _(kids 0 _ eq_refl)(stay _ _ _ _ _ fund gap));unpack ih H px py;
 pose(X:=registers _ _ _ _ (into_raw _ _ _ F key) px);pose(Y:=registers _ _ _ _ (into_raw _ _ _ F key) py).
 - eapply(Rows.install _ _ EquationProgram.sym a F fund);[promote gap py|promote gap px|price_regs F|raw_rows|apply eq_reflexivity].
 - eapply(Rows.install _ _ EquationProgram.reduce a F fund);[promote gap px|promote gap py|price_regs F|raw_rows|apply eq_reflexivity].
Qed.
Theorem trans:branch EquationProgram.trans.
Proof. intros G e a F ext kids fund;pose(N:=level _ _ _ _ fund);pose(D:=part _ _ _ _ fund).
 pose(l:=binary_left G ETrans(a 1)(a 2));pose(r:=binary_right G ETrans(a 1)(a 2)).
 pose(p:=below _ _ _ _ l D);pose(q:=below _ _ _ _ r D).
 pose(il:=imp_elim _ _ _(kids 0 _ eq_refl)(stay _ _ _ _ _ fund l));unpack il H px mid.
 pose(ir:=imp_elim _ _ _(kids 1 _ eq_refl)(stay _ _ _ _ _ fund r));unpack ir K mid' py.
 pose(X:=registers _ _ _ _ (into_raw _ _ _ F p) px);pose(Y:=registers _ _ _ _ (into_raw _ _ _ F q) py);pose(M:=registers _ _ _ _ (into_raw _ _ _ F p) mid).
 eapply(Rows.install _ _ EquationProgram.trans a F fund);[promote l px|promote r py|price_regs F|raw_rows|apply eq_reflexivity].
Qed.
