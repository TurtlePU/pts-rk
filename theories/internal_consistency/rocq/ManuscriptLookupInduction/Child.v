From ManuscriptLookupInduction Require Query Funding.
From ManuscriptLookupExtension Require Extension Step.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptFormationOperator Require Reserve Packet Side.
From ManuscriptWeakPrice Require Price.
From ManuscriptFormationGraph Require RuleGraph CutWalk CutClause.
From SourceInduction Require Import Assembler.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticNormalLookupValues ArithmeticCallArguments ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw e:=(derives _ (model(e 0)(e 1)(Succ(e 0)))).
Local Abbreviation form:=Query.Origin.form.

Lemma service_move G e c j J f (m:extends G J f)(sv:Query.service G e c j):
 Query.service J(acted f e)(rn f c)(rn f j).
Proof. unfold Query.service in *;rewrite <-Query.at_env in sv|-*;rewrite <-result_rename;apply m,sv. Qed.

Lemma request_ren k e c b l i z f:rename_formula f(request k e c b l i z)=
 request k(acted f e)(rn f c)(rn f b)(rn f l)(rn f i)(rn f z).
Proof. unfold request;cbn [rename_formula];rewrite binary_ren,index_ren,ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.

Lemma read G e c k d D v b l i q ix X
 (row:derives G(source e c(form k d D v)))(sv:Query.service G e c(form k d D v))
 (req:derives G(request 814 e c b l i q))(cap:le G q(e 3))
 (lk:derives G(fact(e 1)(Succ(e 0))Lookup[D;ix;X])):derives G(Reserve.typed q d D X c).
Proof. pose(R:=and_right _ _ _ req);pose(T:=and_right _ _ _ R).
 exact(Query.read _ _ _ _ _ _ _ _ _ _ _ _ _ row sv(and_left _ _ _ req)(and_left _ _ _ R)(and_left _ _ _ T)cap(and_right _ _ _ T)lk). Qed.

Lemma grow G z Z0 d D X b c (stage:le G z Z0)(clock:le G b c)
 (old:derives G(Reserve.typed z d D X b)):derives G(Reserve.typed Z0 d D X c).
Proof.
 eapply(Reserve.read _ _ _ _ _ _ _ old);intros J f m inner room packet.
 rewrite Reserve.moved;apply(Reserve.put _ _ _ _ _ _ inner(transitive _ _ _ _ room(m _ stage))).
 eapply(ManuscriptFormationOperator.Packet.read _ _ _ _ _ _ _ packet);intros K g u v fits rows.
 rewrite ManuscriptFormationOperator.Packet.moved;apply(ManuscriptFormationOperator.Packet.put _ _ _ _ _ _ v fits).
 exact(and_intro _ _ _ (and_left _ _ _ rows)(and_intro _ _ _ (and_left _ _ _ (and_right _ _ _ rows))
 (Side.height _ _ _ _ _ _ _ _ (u _ (m _ clock))(and_right _ _ _(and_right _ _ _ rows))))).
Qed.

Lemma below G c j key child tl (eq:derives G(Eq(pair_term j(pair_term key(pair_term child tl)))c)):
 le G(Succ child)c.
Proof. eapply right_equality;[exact eq|];eapply transitive;[apply ArithmeticPairDeductions.left_bound|].
 eapply transitive;apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. Qed.

Ltac marked_move m row sv tr s :=
 pose proof(m _ row)as tr;rewrite source_rename,Query.Origin.form_rename in tr;
 pose proof(service_move _ _ _ _ _ _ m sv)as s;rewrite Query.Origin.form_rename in s.

Theorem forward G e c j tag regs child tl k d D v p l i z ix X
 (M:derives G(model(e 0)(e 1)(Succ(e 0))))(F:derives G(frame e))(eq:derives G(Eq(pair_term j(pair_term(pair_term tag regs)(pair_term child tl)))c))
 (row:derives G(source e child(form k d D v)))(sv:Query.service G e child(form k d D v))
 (req:derives G(request 814 e c p l i z))(lk:derives G(fact(e 1)(Succ(e 0))Lookup[D;ix;X])):
 derives G(Reserve.typed z d D X c).
Proof.
 eapply(Funding.first _ _ _ _ _ _ _ _ _ _ _ _ _ M F eq req).
 intros J f m b len idx q qr cap fit fee;rewrite Reserve.moved.
 marked_move m row sv tr s. moved m lk lookup.
 eapply grow;[exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing Price.scope_levels J q)fee)|
 exact(m _ (ArithmeticCallBounds.forget_successor _ _ _(below _ _ _ _ _ _ eq)))|].
 exact(read _ _ _ _ _ _ _ _ _ _ _ _ _ tr s qr cap lookup).
Qed.

Lemma narrower G q z (fee:le G(it Price.scope_levels q)z):le G(it Schedule.levels q)z.
Proof. exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone Schedule.levels Price.scope_levels ltac:(vm_compute;lia) G q)fee). Qed.

Theorem extension G e (a:nat->term) child p l i z ix X
 (M:derives G(model(e 0)(e 1)(Succ(e 0))))(F:derives G(frame e))
 (guard:derives G(RuleGraph.guard(e 0)(e 1)RuleGraph.extend a))
 (row:derives G(source e child(Physical.declaration a)))
 (sv:Query.service G e child(Physical.declaration a))
 (req:derives G(request 814 e(Step.parent a child)p l i z))
 (lk:derives G(fact(e 1)(Succ(e 0))Lookup[binary GExtend(a 1)(a 4);ix;X])):
 derives G(Step.result z a X child).
Proof.
 eapply(Funding.first G e (Step.parent a child) _ _ _ child (codes []) _ _ _ _ _ M F (eq_reflexivity _ _) req).
 intros J f m b len idx q qr cap fit fee;rewrite Step.moved.
 moved m M raw1. moved m lk lookup;rewrite ArithmeticBinaryConstructors.binary_rename in lookup.
 pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ row)as tr;rewrite source_rename,Extension.decl_ren in tr.
 pose proof(service_move _ _ _ _ _ _ m sv)as s;rewrite Extension.decl_ren in s.
 eapply(Extension.from_child J _ _ q _ _ _ _ _ raw1 fit(narrower _ _ _ fee)gd tr lookup).
 intros K g more j Y old. pose proof(more _ tr)as tr2;rewrite source_rename,Extension.decl_ren in tr2.
 pose proof(service_move _ _ _ _ _ _ more s)as s2;rewrite Extension.decl_ren in s2.
 pose proof(more _ qr)as query;rewrite request_ren in query.
 exact(read K _ _ Query.Origin.type_case _ _ _ _ _ _ _ _ _ tr2 s2 query(more _ cap)old).
Qed.
Print Assumptions forward.
Print Assumptions extension.
