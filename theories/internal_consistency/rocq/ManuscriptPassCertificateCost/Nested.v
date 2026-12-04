(** Whole-certificate growth for a processed body. The two input size
    exponents may already price results of earlier, nested positive hits. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryTraversal ArithmeticSourceModelWitnesses ArithmeticCallSyntax
 ArithmeticCallBounds ArithmeticPairDeductions ArithmeticPairSquaring ArithmeticNumeralDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticExponentLaws ArithmeticDiscreteOrder ArithmeticNaturalTotality.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptPassCertificateCost Require Import Rewrite Double.
From ManuscriptPassCertificateCost Require Growth Physical.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation Q:=Double.ceiling. Local Abbreviation score:=Double.score.
Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
Lemma peel G h x y Z (bound:derives G(Le(pair_term x y)(Q h)))
 (use:forall J f,mv G J f->forall p,derives J(Eq(rn f h)(Succ p))->derives J(Le(rn f x)(Q p))->
 derives J(Le(rn f y)(Q p))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply or_elim;[exact(ArithmeticNormalHistoryTraversal.split G h)| |].
 - apply false_elim;apply(Double.no_pair _ x y);eapply right_equality;
   [unfold Double.ceiling;do 2 apply exponential;apply here|apply under;exact bound].
 - eapply ex_elim;[apply here|].
   match goal with |-derives (?C::map shift_formula (?D::G)) _=>
    pose(m:=fun A(p:derives G A)=>ArithmeticSourceModelWitnesses.under_binder (D::G) C A(under _ _ _ p));pose(e:=r _ _ _(here(map shift_formula(D::G))C)) end.
   pose proof(m _ bound)as b;cbn [rename_formula]in b;rewrite ArithmeticCallSyntax.pair_rename in b.
   assert(b':derives _ (Le(pair_term(rn S x)(rn S y))(Q(Succ(Var 0)))))by
    (eapply right_equality;[unfold Double.ceiling;do 2 apply exponential;exact e|exact b]).
   exact(use _ S m(Var 0)e(Double.pair_child _ _ _ _ true b')(Double.pair_child _ _ _ _ false b')).
Qed.
Definition task (e:env) x B z y d h:=Imp(row(e 1)(e 2)B z x y)
 (Imp(Le B(Q d))(Imp(Le z(Q d))(Imp(Le x(Q h))(Imp(Le(score d h)(e 0))(Le y(Q(score d h))))))).
Definition schema (_:bool):=task(fun i=>Var(6+i))(Var 5)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Lemma exact_at e x v t:instance 5 schema t e x v=task e x(v 0)(v 1)(v 2)(v 3)(v 4).
Proof. unfold instance,schema,task,row;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma small t:bounded(schema t).
Proof. repeat apply bounded_imp;try apply fact_bounded;constructor. Qed.
Lemma regs G e x B z y d h (F:derives G(Growth.facts e))(D:derives G(row(e 1)(e 2)B z x y))(room:derives G(Le(score d h)(e 0))):
 forall i,i<5->derives G(Le(nth i[B;z;y;d;h]Zero)(e 0)).
Proof. intros [|[|[|[|[|i]]]]] n;try lia;first[exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 D)(r _ _ _ F))|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 D)(r _ _ _ F))|exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 3 D)(r _ _ _ F))|
 exact(transitive _ _ _ _ (Double.operand _ d h)room)|exact(transitive _ _ _ _ (Double.source _ d h)room)]. Qed.
Lemma read G e x B z y d h t (I:derives G(instance 5 schema t e x(fun i=>nth i[B;z;y;d;h]Zero)))
 (D:derives G(row(e 1)(e 2)B z x y))(base:derives G(Le B(Q d)))(op:derives G(Le z(Q d)))(src:derives G(Le x(Q h)))
 (room:derives G(Le(score d h)(e 0))):derives G(Le y(Q(score d h))).
Proof. rewrite exact_at in I;exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ I D)base)op)src)room). Qed.
Lemma child G e root x B z y d h (F:derives G(Growth.facts e))(I:derives G(past(both 5 schema)e root))(lt:derives G(Le(Succ x)root))
 (D:derives G(row(e 1)(e 2)B z x y))(base:derives G(Le B(Q d)))(op:derives G(Le z(Q d)))(src:derives G(Le x(Q h)))
 (room:derives G(Le(score d h)(e 0))):derives G(Le y(Q(score d h))).
Proof. exact(read G e x B z y d h true (BoundedWalk.child G 5 schema true e root x(fun i=>nth i[B;z;y;d;h]Zero)I lt(regs _ _ _ _ _ _ _ _ F D room))
 D base op src room). Qed.
Lemma square G z d u (Z:derives G(Le z(Q d)))(sq:derives G(Le u(ArithmeticPairSquaring.square z))):derives G(Le u(Q(Succ d))).
Proof. eapply transitive;[exact sq|apply Double.product;exact Z]. Qed.
Lemma forked G e root w a b u v z z0 z1 d h (F:derives G(Growth.facts e))(I:derives G(past(both 5 schema)e root))
 (top:derives G(Eq(pair_term a b)root))(src:derives G(Le(pair_term a b)(Q h)))(op:derives G(Le z(Q d)))(base:derives G(Le w(Q d)))
 (room:derives G(Le(score d h)(e 0)))
 (sl:derives G(Le z0(ArithmeticPairSquaring.square z)))(sr:derives G(Le z1(ArithmeticPairSquaring.square z)))
 (lo:derives G(row(e 1)(e 2)w z0 a u))(hi:derives G(row(e 1)(e 2)w z1 b v)):
 derives G(Le(pair_term u v)(Q(score d h))).
Proof.
 eapply(peel _ _ _ _ _ src);intros J f m t he lsmall rsmall.
 pose proof(m _ F)as F';rewrite Growth.facts_ren in F'. pose proof(m _ I)as I';rewrite past_ren in I'.
 pose proof(m _ lo)as left;pose proof(m _ hi)as right;unfold row in left,right;rewrite fact_rename in left,right.
 pose proof(m _ top)as rt;cbn [rename_formula]in rt;rewrite ArithmeticCallSyntax.pair_rename in rt.
 pose(next:=Double.step J(rn f d)t).
 assert(score_eq:derives J(Eq(score(rn f d)(rn f h))(Storage.steps 7(score(Succ(rn f d))t))))by
  (eapply transitivity;[unfold Double.score;apply addition_right,multiplication_right;exact he|exact next]).
 assert(fit:derives J(Le(score(Succ(rn f d))t)(rn f(e 0)))).
 { eapply transitive;[exact(Physical.steps_grow 7 _ _)|]. eapply left_equality;[exact score_eq|exact(m _ room)]. }
 pose(B:=transitive _ _ _ _ (m _ base)(Double.bump 1 J(rn f d))).
 pose(ol:=square J(rn f z)(rn f d)(rn f z0)(m _ op)(m _ sl));pose(orr:=square J(rn f z)(rn f d)(rn f z1)(m _ op)(m _ sr)).
 pose(lc:=child J(act f e)(rn f root)(rn f a)(rn f w)(rn f z0)(rn f u)(Succ(rn f d))t F' I'
  (right_equality _ _ _ _ rt(ArithmeticPairDeductions.left_bound _ _ _))left B ol lsmall fit).
 pose(rc:=child J(act f e)(rn f root)(rn f b)(rn f w)(rn f z1)(rn f v)(Succ(rn f d))t F' I'
  (right_equality _ _ _ _ rt(ArithmeticPairDeductions.right_bound _ _ _))right B orr rsmall fit).
 cbn [rename_formula];rewrite ArithmeticCallSyntax.pair_rename;eapply right_equality;[unfold Double.ceiling;do 2 apply exponential;apply symmetry;exact score_eq|
 exact(Double.join _ _ _ _ lc rc)].
Qed.
Lemma step G e x B z y d h (F:derives G(Growth.facts e))(I:derives G(past(both 5 schema)e x))
 (D:derives G(row(e 1)(e 2)B z x y))(raw:derives G(Le B(Q d)))(op:derives G(Le z(Q d)))(src:derives G(Le x(Q h)))
 (room:derives G(Le(score d h)(e 0))):derives G(Le y(Q(score d h))).
Proof.
 eapply(Rewrite.view _ _ _ _ _ _ _ _ (l _ _ _ F)D);intros k J f a m fld chk kids.
 pose proof(m _ F)as ff;rewrite Growth.facts_ren in ff;pose proof(m _ I)as ih;rewrite past_ren in ih.
 cbn [rename_formula];eapply left_equality;[exact(fld 3)|].
 assert(B':derives J(Le(a 0)(Q(rn f d))))by(eapply left_equality;[apply symmetry;destruct k;exact(fld 0)|exact(m _ raw)]).
 assert(z':derives J(Le(a 1)(Q(rn f d))))by(eapply left_equality;[apply symmetry;destruct k;exact(fld 1)|exact(m _ op)]).
 assert(x':derives J(Le(nth 2(output k a)Zero)(Q(rn f h))))by(eapply left_equality;[apply symmetry;exact(fld 2)|exact(m _ src)]).
 destruct k.
 - eapply transitive;[exact x'|apply Double.mono,Double.source].
 - eapply transitive;[exact chk|eapply transitive;[exact B'|apply Double.mono,Double.operand]].
 - eapply transitive;[exact z'|apply Double.mono,Double.operand].
 - exact(forked J(act f e)(rn f x)(a 0)(a 2)(a 3)(a 4)(a 5)(a 1)(a 6)(a 7)(rn f d)(rn f h)
    ff ih(fld 2)x' z' B'(m _ room)(l _ _ _ chk)(r _ _ _ chk)(kids 0 _ eq_refl)(kids 1 _ eq_refl)).
Qed.
Lemma point G e x t(F:derives G(subst_formula e(Growth.facts Var)))(I:derives G(past(both 5 schema)e x)):
 derives G(instance 5 schema t e x Var).
Proof. rewrite Growth.facts_sub in F;rewrite exact_at;do 5 apply imp_intro;eapply step;
 [do 5 apply under;exact F|do 5 apply under;exact I|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Theorem accepted G V H B z x y d h(M:derives G(Rewrite.table V H))(trace:derives G(Rewrite.row V H B z x y))
 (raw:derives G(Le B(Q d)))(op:derives G(Le z(Q d)))(src:derives G(Le x(Q h))):derives G(Le y(Q(score d h))).
Proof.
 pose(e:=fun i=>nth i[Add V(score d h);V;H]Zero).
 assert(F:derives G(Growth.facts e))by exact(and_intro _ _ _ M(ArithmeticAdditionCancellation.extend_right G V(score d h))).
 assert(F':derives G(subst_formula e(Growth.facts Var)))by(rewrite Growth.facts_sub;exact F).
 pose(room:=ArithmeticDigitBounds.extend_left G V(score d h)).
 pose proof(all_elim _ _ x(BoundedWalk.all 5 schema(Growth.facts Var)small point G e F'))as I;rewrite prop_inst in I.
 exact(read G e x B z y d h true(BoundedWalk.read _ 5 schema true e x(fun i=>nth i[B;z;y;d;h]Zero)I
   (regs G e x B z y d h F trace room))trace raw op src room).
Qed.
Print Assumptions accepted.
